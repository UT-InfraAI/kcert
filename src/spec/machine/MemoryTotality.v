(** * Initialization preservation for serial source admission.
    A store can change initialized byte values, but cannot remove their validity.
    This relation does not assert result equality or iteration independence. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory MemoryEquivalence Memref.
Import ListNotations.
Open Scope Z_scope.

Definition cell_initialized (cells:Z->option Z) (address:Z) : Prop :=
  exists byte,cells address=Some byte /\ byte_valid byte.
Definition cells_initialized_extension (first second:Z->option Z) : Prop :=
  forall address,cell_initialized first address -> cell_initialized second address.
Definition memory_initialized_extension (first second:byte_memory) : Prop :=
  forall id,match first id,second id with
  | None,None=>True
  | Some a,Some b=>allocation_header a=allocation_header b /\
      cells_initialized_extension (allocation_cells a) (allocation_cells b)
  | _,_=>False end.

Lemma memory_initialized_extension_refl : forall memory,memory_initialized_extension memory memory.
Proof.
  intros memory id;destruct (memory id);[|exact I].
  split;[reflexivity|intros address H;exact H].
Qed.
Lemma memory_initialized_extension_trans : forall first middle final,
  memory_initialized_extension first middle -> memory_initialized_extension middle final ->
  memory_initialized_extension first final.
Proof.
  intros first middle final Hfirst Hsecond id;specialize (Hfirst id);specialize (Hsecond id).
  destruct (first id),(middle id),(final id);try contradiction;[|exact I].
  destruct Hfirst as [Hab Hi],Hsecond as [Hbc Hj];split;[congruence|intros address Ha;apply Hj,Hi;exact Ha].
Qed.

Lemma write_bytes_initialized_extension : forall cells offset bytes,
  Forall byte_valid bytes -> cells_initialized_extension cells (write_bytes cells offset bytes).
Proof.
  intros cells offset bytes Hbytes address Hin;unfold cell_initialized;unfold write_bytes.
  destruct ((offset<=?address) && (address<?offset+Z.of_nat (length bytes))) eqn:E;[|exact Hin].
  apply Bool.andb_true_iff in E as [Hlo Hhi];apply Z.leb_le in Hlo;apply Z.ltb_lt in Hhi.
  assert (Hbound:(Z.to_nat (address-offset)<length bytes)%nat) by lia.
  destruct (nth_error bytes (Z.to_nat (address-offset))) as [byte|] eqn:Eb.
  - exists byte;split;[reflexivity|apply Forall_forall with (x:=byte) in Hbytes;[exact Hbytes|eapply nth_error_In;exact Eb]].
  - apply nth_error_None in Eb;lia.
Qed.

Theorem byte_store_initialized_extension : forall iw cfg ctx memory id offset width value final,
  eval_byte_store iw cfg ctx memory id offset width value=Returned final ->
  memory_initialized_extension memory final.
Proof.
  intros iw cfg ctx memory id offset width [ty bits|ty] final E;[|discriminate].
  unfold eval_byte_store in E.
  destruct (scalar_type_eqb ty (storage_type width) && value_wfb iw (Bits ty bits));[|discriminate].
  destruct (memory id) as [allocation|] eqn:Ea;[|discriminate].
  destruct (allocation_validb cfg allocation);[|discriminate].
  destruct (byte_access_check cfg ctx WriteAccess allocation offset width);[|discriminate].
  inversion E;subst final;clear E;intros other.
  destruct (Nat.eq_dec other id) as [->|Hother].
  - rewrite Ea,replace_allocation_same;split;[reflexivity|].
    apply write_bytes_initialized_extension,encode_integer_valid.
  - rewrite replace_allocation_other by exact Hother;destruct (memory other);[|exact I].
    split;[reflexivity|intros address H;exact H].
Qed.

Theorem memref_store_initialized_extension : forall iw cfg ctx memory view args value final,
  eval_memref_store iw cfg ctx memory view args value=Returned final ->
  memory_initialized_extension memory final.
Proof.
  intros;unfold eval_memref_store in H.
  destruct (admit_descriptor _ _ _ _) as [[]|reason| |reason|reason];cbn [bind_execution] in H;try discriminate.
  destruct (resolve_memref_access _ _ _) as [offset|reason| |reason|reason];cbn [bind_execution] in H;try discriminate.
  eapply byte_store_initialized_extension;exact H.
Qed.

Lemma read_bytes_initialized_extension : forall count first second offset bytes,
  cells_initialized_extension first second -> read_bytes first offset count=Returned bytes ->
  exists next,read_bytes second offset count=Returned next.
Proof.
  induction count as [|count IH];intros first second offset bytes Hinit E.
  - exists [];reflexivity.
  - cbn [read_bytes] in E;destruct (first offset) as [byte|] eqn:Eb;[|discriminate].
    destruct (byte_validb byte) eqn:Hv;[|discriminate].
    destruct (read_bytes first (offset+1) count) as [rest|reason| |reason|reason] eqn:Er;
      cbn [bind_execution] in E;try discriminate.
    destruct (Hinit offset ltac:(exists byte;split;[exact Eb|apply byte_validb_spec;exact Hv]))
      as [nextbyte [Enext Hvalid]].
    destruct (IH first second (offset+1) rest Hinit Er) as [next Enextbytes].
    exists (nextbyte::next);cbn [read_bytes];rewrite Enext,(proj2 (byte_validb_spec _) Hvalid),Enextbytes;reflexivity.
Qed.

Lemma descriptor_admission_initialized_extension : forall iw cfg first second view,
  memory_initialized_extension first second ->
  admit_descriptor iw cfg first view=admit_descriptor iw cfg second view.
Proof.
  intros iw cfg first second view Hinit;unfold admit_descriptor.
  destruct (descriptor_shape_check iw view);[|reflexivity].
  specialize (Hinit (view_allocation view)).
  destruct (first (view_allocation view)) as [a|],(second (view_allocation view)) as [b|];
    try contradiction;[|reflexivity].
  destruct Hinit as [Hheader _].
  destruct a as [ad ab asize al ar aw ac],b as [bd bb bsize bl br bw bc].
  unfold allocation_header in Hheader;cbn in Hheader;inversion Hheader;subst;reflexivity.
Qed.

Theorem byte_load_initialized_extension : forall iw cfg ctx first second id offset width value,
  memory_initialized_extension first second ->
  eval_byte_load iw cfg ctx first id offset width=Returned value ->
  exists bits,eval_byte_load iw cfg ctx second id offset width=Returned (make_bits iw (storage_type width) bits).
Proof.
  intros iw cfg ctx first second id offset width value Hinit E;unfold eval_byte_load in *.
  pose proof (Hinit id) as Hid.
  destruct (first id) as [a|] eqn:Ea;[|discriminate].
  destruct (second id) as [b|] eqn:Eb;[|contradiction].
  destruct Hid as [Hheader Hcells].
  destruct (allocation_header_checks cfg ctx ReadAccess offset width a b Hheader) as [Hvalid Haccess].
  rewrite <-Hvalid,<-Haccess.
  destruct (allocation_validb cfg a);[|discriminate].
  destruct (byte_access_check cfg ctx ReadAccess a offset width);[|discriminate].
  destruct (read_bytes (allocation_cells a) offset (storage_bytes width)) as [bytes|reason| |reason|reason] eqn:Er;
    cbn [bind_execution] in E;try discriminate.
  destruct (read_bytes_initialized_extension _ _ _ _ _ Hcells Er) as [next Enext].
  rewrite Enext;cbn [bind_execution];eexists;reflexivity.
Qed.

Theorem memref_load_initialized_extension : forall iw cfg ctx first second view args value,
  memory_initialized_extension first second ->
  eval_memref_load iw cfg ctx first view args=Returned value ->
  exists bits,eval_memref_load iw cfg ctx second view args=
    Returned (make_bits iw (storage_type (view_element view)) bits).
Proof.
  intros iw cfg ctx first second view args value Hinit E;unfold eval_memref_load in *.
  rewrite <-(descriptor_admission_initialized_extension _ _ _ _ _ Hinit).
  destruct (admit_descriptor iw cfg first view) as [[]|reason| |reason|reason];cbn [bind_execution] in *;try discriminate.
  destruct (resolve_memref_access iw view args) as [offset|reason| |reason|reason];cbn [bind_execution] in *;try discriminate.
  eapply byte_load_initialized_extension;eassumption.
Qed.

Theorem byte_store_ready_total : forall iw cfg ctx first second id offset width initial before bits,
  memory_initialized_extension first second ->
  eval_byte_store iw cfg ctx first id offset width initial=Returned before ->
  value_well_formed iw (Bits (storage_type width) bits) ->
  exists final,eval_byte_store iw cfg ctx second id offset width (Bits (storage_type width) bits)=Returned final /\
    memory_initialized_extension second final.
Proof.
  intros iw cfg ctx first second id offset width [ty raw|ty] before bits Hinit E Hbits;[|discriminate].
  unfold eval_byte_store in E.
  destruct (scalar_type_eqb ty (storage_type width) && value_wfb iw (Bits ty raw));[|discriminate].
  destruct (first id) as [a|] eqn:Ea;[|discriminate].
  destruct (allocation_validb cfg a) eqn:Ev;[|discriminate].
  destruct (byte_access_check cfg ctx WriteAccess a offset width) eqn:Ex;[|discriminate].
  specialize (Hinit id);rewrite Ea in Hinit.
  destruct (second id) as [b|] eqn:Eb;[|contradiction].
  destruct Hinit as [Hheader _].
  destruct (allocation_header_checks cfg ctx WriteAccess offset width a b Hheader) as [Evalid Eaccess].
  assert (Estore:eval_byte_store iw cfg ctx second id offset width (Bits (storage_type width) bits)=
    Returned (replace_allocation second id (with_cells b (write_bytes (allocation_cells b) offset
      (encode_integer (config_byte_order cfg) width bits))))).
  { unfold eval_byte_store;rewrite (proj2 (scalar_type_eqb_spec _ _) eq_refl),(proj2 (value_wfb_spec _ _) Hbits).
    cbn [andb];rewrite Eb,<-Evalid,<-Eaccess,Ev,Ex;reflexivity. }
  eexists;split;[exact Estore|eapply byte_store_initialized_extension;exact Estore].
Qed.

Theorem memref_store_ready_total : forall iw cfg ctx first second view args initial before bits,
  memory_initialized_extension first second ->
  eval_memref_store iw cfg ctx first view args initial=Returned before ->
  value_well_formed iw (Bits (storage_type (view_element view)) bits) ->
  exists final,eval_memref_store iw cfg ctx second view args (Bits (storage_type (view_element view)) bits)=Returned final /\
    memory_initialized_extension second final.
Proof.
  intros iw cfg ctx first second view args initial before bits Hinit E Hbits;unfold eval_memref_store in *.
  rewrite <-(descriptor_admission_initialized_extension _ _ _ _ _ Hinit).
  destruct (admit_descriptor iw cfg first view) as [[]|reason| |reason|reason];cbn [bind_execution] in *;try discriminate.
  destruct (resolve_memref_access iw view args) as [offset|reason| |reason|reason];cbn [bind_execution] in *;try discriminate.
  eapply byte_store_ready_total;eassumption.
Qed.

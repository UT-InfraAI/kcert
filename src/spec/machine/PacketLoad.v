(** * Actual typed-load byte correspondence for packet carriers. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory TypedStorage TypedMemory PacketTransport VectorTransport.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

Theorem packet_typed_load_encoding : forall iw cfg ctx memory id offset kind value,
  eval_typed_byte_load iw cfg ctx memory id offset kind=Returned value ->
  exists allocation,memory id=Some allocation /\
    read_bytes (allocation_cells allocation) offset (typed_storage_bytes kind)=
      Returned (typed_storage_encode (config_byte_order cfg) value).
Proof.
  intros iw cfg ctx memory id offset kind value E.
  apply typed_byte_load_spec in E as [Hkind E].
  unfold eval_byte_load in E.
  destruct (memory id) as [allocation|] eqn:Em;[|discriminate].
  destruct (allocation_validb cfg allocation);[|discriminate].
  destruct (byte_access_check cfg ctx ReadAccess allocation offset (storage_representation kind));[|discriminate].
  destruct (read_bytes (allocation_cells allocation) offset (storage_bytes (storage_representation kind)))
    as [bytes|r| |r|r] eqn:Eread;cbn [bind_execution] in E;try discriminate.
  destruct (read_bytes_valid _ _ _ _ Eread) as [Hlength Hbytes].
  pose proof (decode_integer_range (config_byte_order cfg) bytes Hbytes) as Hrange.
  rewrite Hlength,storage_capacity with (iw:=iw) in Hrange.
  unfold make_bits,normalize_bits in E;rewrite Z.mod_small in E by exact Hrange.
  destruct value as [actual bits];cbn in Hkind;subst actual.
  unfold storage_container in E;cbn in E;inversion E;subst bits.
  exists allocation;split;[reflexivity|].
  unfold typed_storage_encode;cbn [typed_storage_kind typed_storage_bits].
  rewrite encode_decode_integer by assumption;exact Eread.
Qed.

Theorem fp16_pair_load_bytes : forall iw cfg ctx memory id offset first second,
  eval_typed_byte_load iw cfg ctx memory id offset (FloatingStorage Binary16)=Returned first ->
  eval_typed_byte_load iw cfg ctx memory id (offset+2) (FloatingStorage Binary16)=Returned second ->
  exists allocation,memory id=Some allocation /\
    read_bytes (allocation_cells allocation) offset 4=
      Returned (typed_storage_encode (config_byte_order cfg) first++typed_storage_encode (config_byte_order cfg) second).
Proof.
  intros iw cfg ctx memory id offset first second Ef Es.
  destruct (packet_typed_load_encoding _ _ _ _ _ _ _ _ Ef) as [allocation [Em Efirst]].
  destruct (packet_typed_load_encoding _ _ _ _ _ _ _ _ Es) as [after [Ea Esecond]].
  rewrite Em in Ea;inversion Ea;subst after.
  exists allocation;split;[exact Em|].
  replace 4%nat with (2+2)%nat by reflexivity.
  change (read_bytes (allocation_cells allocation) offset 2=
    Returned (typed_storage_encode (config_byte_order cfg) first)) in Efirst.
  change (read_bytes (allocation_cells allocation) (offset+2) 2=
    Returned (typed_storage_encode (config_byte_order cfg) second)) in Esecond.
  rewrite (read_bytes_consecutive_expansion 2 2 (allocation_cells allocation) offset).
  change (bind_execution (read_bytes (allocation_cells allocation) offset 2)
    (fun prefix=>bind_execution (read_bytes (allocation_cells allocation) (offset+2) 2)
      (fun suffix=>Returned (prefix++suffix)))=
    Returned (typed_storage_encode (config_byte_order cfg) first++typed_storage_encode (config_byte_order cfg) second)).
  rewrite Efirst,Esecond;reflexivity.
Qed.

Theorem fp16_pair_actual_load_carrier : forall iw cfg ctx memory id offset first second carrier,
  eval_typed_byte_load iw cfg ctx memory id offset (FloatingStorage Binary16)=Returned first ->
  eval_typed_byte_load iw cfg ctx memory id (offset+2) (FloatingStorage Binary16)=Returned second ->
  eval_typed_byte_load iw cfg ctx memory id offset (IntegerStorage Store32)=Returned carrier ->
  fp16_pair_carrier (config_byte_order cfg) (typed_storage_bits first) (typed_storage_bits second)=Some carrier.
Proof.
  intros iw cfg ctx memory id offset first second carrier Ef Es Ec.
  pose proof (proj1 (typed_byte_load_spec _ _ _ _ _ _ _ _) Ef) as [Hfirst _].
  pose proof (proj1 (typed_byte_load_spec _ _ _ _ _ _ _ _) Es) as [Hsecond _].
  pose proof (proj1 (typed_byte_load_spec _ _ _ _ _ _ _ _) Ec) as [Hcarrier _].
  destruct (fp16_pair_load_bytes _ _ _ _ _ _ _ _ Ef Es) as [allocation [Em Ehalves]].
  destruct (packet_typed_load_encoding _ _ _ _ _ _ _ _ Ec) as [after [Ea Eword]].
  rewrite Em in Ea;inversion Ea;subst after.
  change (read_bytes (allocation_cells allocation) offset 4=Returned (typed_storage_encode (config_byte_order cfg) carrier)) in Eword.
  rewrite Ehalves in Eword;inversion Eword as [Ebytes].
  destruct first as [first_kind first_bits],second as [second_kind second_bits];cbn in Hfirst,Hsecond;subst first_kind second_kind.
  unfold fp16_pair_carrier,fp16_storage;cbn [typed_storage_bits].
  rewrite Ebytes,<-Hcarrier;apply typed_storage_decode_encode;eapply typed_byte_load_valid;exact Ec.
Qed.

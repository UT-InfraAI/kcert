(** * Bounds and actual-address guards for typed memory packets.
    These arithmetic laws do not select a target transport capability. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar Structured NormalizedVector.
From Kcert.Spec.machine Require Import TypedStorage PacketTransport.
From Kcert.Spec.target Require Import Vector.
Open Scope Z_scope.

Definition packet_native_guard capabilities width kind address index extent :=
  (0<=?index) && (Z.of_nat width<=?extent) && (index<=?extent-Z.of_nat width) &&
    vector_native_alignment_guard capabilities (address+Z.of_nat (typed_storage_bytes kind)*index).
Theorem packet_native_guard_sound : forall capabilities width kind address index extent,
  vector_transport_capabilities_valid capabilities ->
  packet_native_guard capabilities width kind address index extent=true ->
  0<=index /\ index+Z.of_nat width<=extent /\
  (address+Z.of_nat (typed_storage_bytes kind)*index) mod vector_required_alignment capabilities=0.
Proof.
  intros capabilities width kind address index extent Hcaps Hguard;unfold packet_native_guard in Hguard.
  rewrite !Bool.andb_true_iff,!Z.leb_le in Hguard;destruct Hguard as [[[Hindex Hextent] Hlast] Halign].
  split;[exact Hindex|];split;[lia|eapply vector_native_alignment_guard_sound;eassumption].
Qed.
Theorem packet_guard_indices_safe : forall capabilities width kind address index extent half,
  vector_transport_capabilities_valid capabilities -> extent<half ->
  packet_native_guard capabilities width kind address index extent=true ->
  forall lane,0<=lane<Z.of_nat width -> 0<=index+lane<half /\ index+lane<extent.
Proof.
  intros capabilities width kind address index extent half Hcaps Hextent Hguard lane Hlane.
  destruct (packet_native_guard_sound _ _ _ _ _ _ Hcaps Hguard) as [Hindex [Hlast Halign]];lia.
Qed.
Definition packet_wrapped_alignment_guard bits capabilities address byte_offset :=
  let modulus:=2^bits in
  Z.land ((address mod modulus+byte_offset mod modulus) mod modulus)
    (vector_required_alignment capabilities-1) =? 0.
Theorem packet_wrapped_alignment_exact : forall bits capabilities address byte_offset,
  0<=bits -> vector_transport_capabilities_valid capabilities ->
  Z.log2 (vector_required_alignment capabilities)<=bits ->
  packet_wrapped_alignment_guard bits capabilities address byte_offset=
    vector_native_alignment_guard capabilities (address+byte_offset).
Proof.
  intros bits capabilities address byte_offset Hbits [Hpositive [Hpower Hshapes]] Hfits.
  unfold packet_wrapped_alignment_guard,vector_native_alignment_guard.
  rewrite <-Z.add_mod by (apply Z.pow_nonzero;[discriminate|exact Hbits]).
  rewrite Hpower.
  replace (2^Z.log2 (vector_required_alignment capabilities)-1)
    with (Z.ones (Z.log2 (vector_required_alignment capabilities)))
    by (rewrite Z.ones_equiv;unfold Z.pred;lia).
  rewrite Z.land_ones by apply Z.log2_nonneg.
  rewrite Z.mod_mod_divide by (apply normalized_vector_alignment_power_divides;split;[apply Z.log2_nonneg|exact Hfits]).
  reflexivity.
Qed.
Definition packet_wrapped_native_guard bits capabilities width kind address index extent :=
  (0<=?index) && (Z.of_nat width<=?extent) && (index<=?extent-Z.of_nat width) &&
    packet_wrapped_alignment_guard bits capabilities address (Z.of_nat (typed_storage_bytes kind)*index).
Theorem packet_wrapped_native_guard_exact : forall bits capabilities width kind address index extent,
  0<=bits -> vector_transport_capabilities_valid capabilities ->
  Z.log2 (vector_required_alignment capabilities)<=bits ->
  packet_wrapped_native_guard bits capabilities width kind address index extent=
    packet_native_guard capabilities width kind address index extent.
Proof.
  intros;unfold packet_wrapped_native_guard,packet_native_guard.
  rewrite packet_wrapped_alignment_exact by assumption;reflexivity.
Qed.
Theorem packet_wrapped_native_guard_sound : forall bits capabilities width kind address index extent,
  0<=bits -> vector_transport_capabilities_valid capabilities ->
  Z.log2 (vector_required_alignment capabilities)<=bits ->
  packet_wrapped_native_guard bits capabilities width kind address index extent=true ->
  0<=index /\ index+Z.of_nat width<=extent /\
  (address+Z.of_nat (typed_storage_bytes kind)*index) mod vector_required_alignment capabilities=0.
Proof.
  intros bits capabilities width kind address index extent Hbits Hcaps Hfits Hguard.
  rewrite packet_wrapped_native_guard_exact in Hguard by assumption.
  eapply packet_native_guard_sound;eassumption.
Qed.
Theorem packet_extent_subtraction_safe : forall iw width extent,
  0<=Z.of_nat width<=scalar_half iw Index ->
  0<=extent<scalar_half iw Index -> signed_index_range iw (extent-Z.of_nat width).
Proof. intros;unfold signed_index_range;lia. Qed.

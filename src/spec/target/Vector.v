(** * Checked target data for non-atomic typed memory transport.
    Hardware conformance remains the existing target obligation. Capability
    selection does not establish pass grouping or source refinement. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingValue.
From Kcert.Spec.machine Require Import ByteEncoding Memref TypedStorage VectorTransport LaneReordering.
Import ListNotations.
Open Scope Z_scope.

Record vector_transport_shape := {
  transport_width:nat;
  transport_kind:storage_kind;
  transport_space:address_space
}.
Definition vector_transport_shape_eqb first second :=
  Nat.eqb (transport_width first) (transport_width second) &&
  storage_kind_eqb (transport_kind first) (transport_kind second) &&
  space_eqb (transport_space first) (transport_space second).
Theorem vector_transport_shape_eqb_spec : forall first second,
  vector_transport_shape_eqb first second=true <-> first=second.
Proof.
  intros [fw fk fs] [sw sk ss];unfold vector_transport_shape_eqb;cbn.
  rewrite !Bool.andb_true_iff,Nat.eqb_eq,storage_kind_eqb_spec,space_eqb_spec;
    split;[intros [[-> ->] ->];reflexivity|intros E;inversion E;auto].
Qed.

Inductive vector_lane_layout := ContiguousLaneStorage.
Inductive vector_lane_order := UnspecifiedElementOrder.
Inductive vector_atomicity := ScalarElementGuarantees.
Record vector_transport_capabilities := {
  vector_supported_shapes:list vector_transport_shape;
  vector_required_alignment:Z;
  vector_storage_layout:vector_lane_layout;
  vector_element_order:vector_lane_order;
  vector_atomicity_guarantee:vector_atomicity
}.
Definition vector_four_shapeb shape :=
  Nat.eqb (transport_width shape) 4 && vector_four_kindb (transport_kind shape) &&
  space_eqb (transport_space shape) GlobalSpace.
Definition vector_fp16_eight_shapeb shape :=
  Nat.eqb (transport_width shape) 8 && storage_kind_eqb (transport_kind shape) (FloatingStorage Binary16) &&
  space_eqb (transport_space shape) GlobalSpace.
Definition vector_bf16_eight_shapeb shape :=
  Nat.eqb (transport_width shape) 8 && storage_kind_eqb (transport_kind shape) (FloatingStorage BFloat16) &&
  space_eqb (transport_space shape) GlobalSpace.
Definition vector_transport_fragmentb shape :=
  vector_four_shapeb shape || vector_fp16_eight_shapeb shape || vector_bf16_eight_shapeb shape.
Definition vector_transport_fragment shape :=
  ((transport_width shape=4%nat /\
    (transport_kind shape=IntegerStorage Store32 \/ transport_kind shape=FloatingStorage Binary32)) \/
   (transport_width shape=8%nat /\
    (transport_kind shape=FloatingStorage Binary16 \/ transport_kind shape=FloatingStorage BFloat16))) /\
  transport_space shape=GlobalSpace.
Definition vector_transport_capabilitiesb capabilities :=
  (0 <? vector_required_alignment capabilities) &&
  (vector_required_alignment capabilities =? 2 ^ Z.log2 (vector_required_alignment capabilities)) &&
  forallb vector_transport_fragmentb (vector_supported_shapes capabilities).
Definition vector_transport_capabilities_valid capabilities :=
  0 < vector_required_alignment capabilities /\
  vector_required_alignment capabilities=2 ^ Z.log2 (vector_required_alignment capabilities) /\
  Forall vector_transport_fragment (vector_supported_shapes capabilities).

Theorem vector_four_shapeb_spec : forall shape,
  vector_four_shapeb shape=true <-> transport_width shape=4%nat /\
    (transport_kind shape=IntegerStorage Store32 \/ transport_kind shape=FloatingStorage Binary32) /\
    transport_space shape=GlobalSpace.
Proof.
  intros;unfold vector_four_shapeb;rewrite !Bool.andb_true_iff,Nat.eqb_eq,vector_four_kind_exact,space_eqb_spec;tauto.
Qed.
Theorem vector_fp16_eight_shapeb_spec : forall shape,
  vector_fp16_eight_shapeb shape=true <-> transport_width shape=8%nat /\
    transport_kind shape=FloatingStorage Binary16 /\ transport_space shape=GlobalSpace.
Proof.
  intros;unfold vector_fp16_eight_shapeb;rewrite !Bool.andb_true_iff,Nat.eqb_eq,storage_kind_eqb_spec,space_eqb_spec;tauto.
Qed.
Theorem vector_transport_fragmentb_spec : forall shape,
  vector_transport_fragmentb shape=true <-> vector_transport_fragment shape.
Proof.
  intros;unfold vector_transport_fragmentb,vector_transport_fragment.
  unfold vector_bf16_eight_shapeb.
  rewrite !Bool.orb_true_iff,vector_four_shapeb_spec,vector_fp16_eight_shapeb_spec,
    !Bool.andb_true_iff,Nat.eqb_eq,storage_kind_eqb_spec,space_eqb_spec;tauto.
Qed.
Theorem vector_transport_fragment_size : forall shape,
  vector_transport_fragment shape ->
  (transport_width shape*typed_storage_bytes (transport_kind shape))%nat=16%nat.
Proof.
  intros shape [[[Hwidth [Hkind|Hkind]]|[Hwidth [Hkind|Hkind]]] Hspace];rewrite Hwidth,Hkind;reflexivity.
Qed.
Theorem vector_transport_capabilitiesb_spec : forall capabilities,
  vector_transport_capabilitiesb capabilities=true <-> vector_transport_capabilities_valid capabilities.
Proof.
  intros;unfold vector_transport_capabilitiesb,vector_transport_capabilities_valid.
  rewrite !Bool.andb_true_iff,Z.ltb_lt,Z.eqb_eq,forallb_forall,Forall_forall.
  setoid_rewrite vector_transport_fragmentb_spec;tauto.
Qed.

Record checked_vector_transport_capabilities := {
  checked_vector_capabilities:vector_transport_capabilities;
  checked_vector_capabilities_valid:vector_transport_capabilities_valid checked_vector_capabilities
}.
Definition check_vector_transport_capabilities (capabilities:vector_transport_capabilities) : option checked_vector_transport_capabilities.
Proof.
  destruct (vector_transport_capabilitiesb capabilities) eqn:E;[|exact None].
  exact (Some {|checked_vector_capabilities:=capabilities;
    checked_vector_capabilities_valid:=proj1 (vector_transport_capabilitiesb_spec _) E|}).
Defined.

Definition vector_transport_supportedb capabilities shape :=
  vector_transport_capabilitiesb capabilities &&
  existsb (vector_transport_shape_eqb shape) (vector_supported_shapes capabilities).
Theorem vector_transport_supportedb_sound : forall capabilities shape,
  vector_transport_supportedb capabilities shape=true ->
  vector_transport_capabilities_valid capabilities /\
  In shape (vector_supported_shapes capabilities) /\
  vector_transport_fragment shape.
Proof.
  intros capabilities shape H;unfold vector_transport_supportedb in H;
    apply Bool.andb_true_iff in H as [Hvalid Hin].
  apply vector_transport_capabilitiesb_spec in Hvalid.
  apply existsb_exists in Hin as [found [Hin E]];apply vector_transport_shape_eqb_spec in E;subst found.
  split;[exact Hvalid|];split;[exact Hin|].
  destruct Hvalid as [Hpositive [Halign Hall]];apply Forall_forall with (x:=shape) in Hall;assumption.
Qed.

(** The guard uses the canonical address supplied by the native mapping. *)
Definition vector_native_alignment_guard capabilities canonical_address :=
  canonical_address mod vector_required_alignment capabilities =? 0.
Theorem vector_native_alignment_guard_sound : forall capabilities canonical_address,
  vector_transport_capabilities_valid capabilities ->
  vector_native_alignment_guard capabilities canonical_address=true ->
  canonical_address mod vector_required_alignment capabilities=0.
Proof. intros capabilities canonical_address Hvalid H;unfold vector_native_alignment_guard in H;apply Z.eqb_eq;exact H. Qed.

Theorem vector_capability_alignment_power : forall capabilities,
  vector_transport_capabilities_valid capabilities ->
  exists exponent,0<=exponent /\ vector_required_alignment capabilities=2^exponent.
Proof.
  intros capabilities [Hpositive [Hpower Hshapes]];exists (Z.log2 (vector_required_alignment capabilities));
    split;[apply Z.log2_nonneg|exact Hpower].
Qed.

Theorem vector_capability_retains_scalar_atomicity : forall capabilities,
  vector_atomicity_guarantee capabilities=ScalarElementGuarantees.
Proof. intros;destruct (vector_atomicity_guarantee capabilities);reflexivity. Qed.
Theorem vector_capability_retains_unspecified_order : forall capabilities,
  vector_element_order capabilities=UnspecifiedElementOrder.
Proof. intros;destruct (vector_element_order capabilities);reflexivity. Qed.
Theorem vector_capability_retains_lane_storage : forall capabilities,
  vector_storage_layout capabilities=ContiguousLaneStorage.
Proof. intros;destruct (vector_storage_layout capabilities);reflexivity. Qed.

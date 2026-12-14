(** * Generated typed four-lane memory groups.
    Fixed offsets determine the scalar expansion. Native transport has a
    separate checked target capability and an actual-address guard. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding StructuredIR StaticTypes
  NormalizedTypes NormalizedPrimitive Structured.
From Kcert.Spec.machine Require Import ByteEncoding Memref TypedStorage VectorTransport.
From Kcert.Spec.target Require Import Vector.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.

Inductive normalized_vector_memory_mode := NormalizedVectorLoad | NormalizedVectorStore.
Record normalized_vector_transport := {
  normalized_vector_mode:normalized_vector_memory_mode;
  normalized_vector_kind:storage_kind;
  normalized_vector_view:nat;
  normalized_vector_view_type:normalized_type;
  normalized_vector_index:nat;
  normalized_vector_lanes:lane_four nat;
  normalized_vector_fresh_base:nat
}.

Definition normalized_vector_scalar_type kind := match kind with
  | IntegerStorage Store32=>NormalizedInteger 32 Signless
  | FloatingStorage Binary32=>NormalizedFloating Binary32
  | _=>UnsupportedType "unsupported vector element" end.
Definition normalized_vector_viewb kind ty := match kind,ty with
  | IntegerStorage Store32,NormalizedMemref 32 GlobalSpace [_] NormalizedIdentity=>true
  | FloatingStorage Binary32,NormalizedFloatingMemref Binary32 GlobalSpace [_] NormalizedIdentity=>true
  | _,_=>false end.
Definition normalized_vector_shapeb transport :=
  vector_four_kindb (normalized_vector_kind transport) &&
  normalized_vector_viewb (normalized_vector_kind transport) (normalized_vector_view_type transport).
Definition normalized_vector_shape transport : vector_transport_shape :=
  {|transport_width:=4;transport_kind:=normalized_vector_kind transport;transport_space:=GlobalSpace|}.
Theorem normalized_vector_shape_supported_fragment : forall transport,
  normalized_vector_shapeb transport=true -> vector_four_shapeb (normalized_vector_shape transport)=true.
Proof.
  intros transport H;unfold normalized_vector_shapeb in H;apply Bool.andb_true_iff in H as [Hkind Hview].
  unfold vector_four_shapeb,normalized_vector_shape;cbn;rewrite Hkind;reflexivity.
Qed.

Definition normalized_vector_constant id value : normalized_primitive :=
  {|primitive_name:="arith.constant";primitive_operands:=[];primitive_results:=[(id,NormalizedIndex)];
    primitive_attributes:=[("value",IntegerLiteral value NormalizedIndex)];
    primitive_region_count:=0;primitive_static_site:=N.of_nat id|}.
Definition normalized_vector_add id first second : normalized_primitive :=
  {|primitive_name:="arith.addi";primitive_operands:=[(first,NormalizedIndex);(second,NormalizedIndex)];
    primitive_results:=[(id,NormalizedIndex)];primitive_attributes:=[];
    primitive_region_count:=0;primitive_static_site:=N.of_nat id|}.
Definition normalized_vector_index_prefix transport :=
  let base:=normalized_vector_fresh_base transport in
  let index:=normalized_vector_index transport in
  [normalized_vector_constant base 1;
   normalized_vector_constant (base+1)%nat 2;
   normalized_vector_constant (base+2)%nat 3;
   normalized_vector_add (base+3)%nat index base;
   normalized_vector_add (base+4)%nat index (base+1)%nat;
   normalized_vector_add (base+5)%nat index (base+2)%nat].
Definition normalized_vector_indices transport : lane_four nat :=
  {|lane_zero:=normalized_vector_index transport;
    lane_one:=(normalized_vector_fresh_base transport+3)%nat;
    lane_two:=(normalized_vector_fresh_base transport+4)%nat;
    lane_three:=(normalized_vector_fresh_base transport+5)%nat|}.
Definition normalized_vector_lane_operation transport index lane : normalized_primitive :=
  let scalar:=normalized_vector_scalar_type (normalized_vector_kind transport) in
  let view:=(normalized_vector_view transport,normalized_vector_view_type transport) in
  match normalized_vector_mode transport with
  | NormalizedVectorLoad=>
      {|primitive_name:="memref.load";primitive_operands:=[view;(index,NormalizedIndex)];
        primitive_results:=[(lane,scalar)];primitive_attributes:=[];
        primitive_region_count:=0;primitive_static_site:=N.of_nat lane|}
  | NormalizedVectorStore=>
      {|primitive_name:="memref.store";primitive_operands:=[(lane,scalar);view;(index,NormalizedIndex)];
        primitive_results:=[];primitive_attributes:=[];
        primitive_region_count:=0;primitive_static_site:=N.of_nat index|}
  end.
Definition normalized_vector_memory_expansion transport :=
  map (fun pair=>normalized_vector_lane_operation transport (fst pair) (snd pair))
    (combine (four_lanes (normalized_vector_indices transport))
      (four_lanes (normalized_vector_lanes transport))).
Definition normalized_vector_expansion transport :=
  normalized_vector_index_prefix transport ++ normalized_vector_memory_expansion transport.
Definition normalized_vector_arithmetic_ids transport := seq (normalized_vector_fresh_base transport) 6.

Theorem normalized_vector_expansion_length : forall transport,
  List.length (normalized_vector_expansion transport)=10%nat.
Proof. intros;destruct transport as [mode kind view ty index [a b c d] base];reflexivity. Qed.
Theorem normalized_vector_arithmetic_ids_unique : forall transport,
  NoDup (normalized_vector_arithmetic_ids transport).
Proof. intros;apply seq_NoDup. Qed.
Theorem normalized_vector_fixed_indices : forall transport,
  four_lanes (normalized_vector_indices transport)=
    [normalized_vector_index transport;(normalized_vector_fresh_base transport+3)%nat;
      (normalized_vector_fresh_base transport+4)%nat;(normalized_vector_fresh_base transport+5)%nat].
Proof. reflexivity. Qed.
Theorem normalized_vector_memory_expansion_length : forall transport,
  List.length (normalized_vector_memory_expansion transport)=4%nat.
Proof. intros;destruct (normalized_vector_lanes transport);reflexivity. Qed.

Fixpoint decode_normalized_primitive_sequence iw env sources : option (list structured_instruction*type_environment) :=
  match sources with
  | []=>Some ([],env)
  | source::rest=>match decode_normalized_primitive iw env source with
    | Some (instruction,middle)=>match decode_normalized_primitive_sequence iw middle rest with
      | Some (instructions,final)=>Some (instruction::instructions,final)
      | None=>None end
    | None=>None end
  end.
Inductive normalized_primitive_sequence_corresponds (iw:index_width) :
    type_environment -> list normalized_primitive -> list structured_instruction -> type_environment -> Prop :=
  | PrimitiveSequenceEnd : forall env,normalized_primitive_sequence_corresponds iw env [] [] env
  | PrimitiveSequenceDo : forall env source instruction middle sources instructions final,
      normalized_primitive_corresponds iw env source instruction middle ->
      normalized_primitive_sequence_corresponds iw middle sources instructions final ->
      normalized_primitive_sequence_corresponds iw env (source::sources) (instruction::instructions) final.
Theorem decode_normalized_primitive_sequence_sound : forall iw env sources instructions final,
  decode_normalized_primitive_sequence iw env sources=Some (instructions,final) ->
  normalized_primitive_sequence_corresponds iw env sources instructions final.
Proof.
  intros iw env sources;revert env;induction sources as [|source rest IH];intros env instructions final E;cbn in E.
  - inversion E;constructor.
  - destruct (decode_normalized_primitive iw env source) as [[instruction middle]|] eqn:Ehead;[|discriminate].
    destruct (decode_normalized_primitive_sequence iw middle rest) as [[tail after]|] eqn:Etail;[|discriminate].
    inversion E;subst;econstructor;[apply decode_normalized_primitive_sound;exact Ehead|apply IH;exact Etail].
Qed.
Definition decode_normalized_vector_transport iw env transport :=
  if normalized_vector_shapeb transport then
    decode_normalized_primitive_sequence iw env (normalized_vector_expansion transport)
  else None.
Theorem decode_normalized_vector_transport_sound : forall iw env transport instructions final,
  decode_normalized_vector_transport iw env transport=Some (instructions,final) ->
  normalized_vector_shapeb transport=true /\
  normalized_primitive_sequence_corresponds iw env (normalized_vector_expansion transport) instructions final.
Proof.
  intros iw env transport instructions final E;unfold decode_normalized_vector_transport in E.
  destruct (normalized_vector_shapeb transport) eqn:Eshape;[|discriminate].
  split;[reflexivity|apply decode_normalized_primitive_sequence_sound;exact E].
Qed.

(** Both bounds and alignment are required before native wide transport.
    The guard rejects a short extent before any vector lane is accessed. *)
Definition normalized_vector_native_guard capabilities view_address index extent :=
  (0<=?index) && (4<=?extent) && (index<=?extent-4) &&
    vector_native_alignment_guard capabilities (view_address+4*index).
Theorem normalized_vector_native_guard_sound : forall capabilities view_address index extent,
  vector_transport_capabilities_valid capabilities ->
  normalized_vector_native_guard capabilities view_address index extent=true ->
  0<=index /\ index+3<extent /\
  (view_address+4*index) mod vector_required_alignment capabilities=0.
Proof.
  intros capabilities view_address index extent Hcaps Hguard;unfold normalized_vector_native_guard in Hguard.
  rewrite !Bool.andb_true_iff,!Z.leb_le in Hguard;destruct Hguard as [[[Hindex Hextent] Hlast] Halign].
  split;[exact Hindex|];split;[lia|eapply vector_native_alignment_guard_sound;eassumption].
Qed.
Theorem normalized_vector_guard_indices_safe : forall capabilities address index extent half,
  vector_transport_capabilities_valid capabilities -> extent<half ->
  normalized_vector_native_guard capabilities address index extent=true ->
  forall lane,0<=lane<4 -> 0<=index+lane<half /\ index+lane<extent.
Proof.
  intros capabilities address index extent half Hcaps Hextent Hguard lane Hlane.
  destruct (normalized_vector_native_guard_sound _ _ _ _ Hcaps Hguard) as [Hindex [Hlast Halign]];lia.
Qed.

(** Address additions may wrap in the index container. A fitting power-of-two
    mask retains the actual address residue. *)
Definition normalized_vector_wrapped_alignment_guard bits capabilities address index :=
  let modulus:=2^bits in
  Z.land ((address mod modulus+(4*index) mod modulus) mod modulus)
    (vector_required_alignment capabilities-1) =? 0.
Theorem normalized_vector_alignment_power_divides : forall bits exponent,
  0<=exponent<=bits -> (2^exponent | 2^bits).
Proof.
  intros bits exponent H;exists (2^(bits-exponent)).
  replace (2^bits) with (2^exponent*2^(bits-exponent)).
  - ring.
  - rewrite <-Z.pow_add_r by lia;f_equal;lia.
Qed.
Theorem normalized_vector_wrapped_alignment_exact : forall bits capabilities address index,
  0<=bits -> vector_transport_capabilities_valid capabilities ->
  Z.log2 (vector_required_alignment capabilities)<=bits ->
  normalized_vector_wrapped_alignment_guard bits capabilities address index=
    vector_native_alignment_guard capabilities (address+4*index).
Proof.
  intros bits capabilities address index Hbits [Hpositive [Hpower Hshapes]] Hfits.
  unfold normalized_vector_wrapped_alignment_guard,vector_native_alignment_guard.
  rewrite <-Z.add_mod by (apply Z.pow_nonzero;[discriminate|exact Hbits]).
  rewrite Hpower.
  replace (2^Z.log2 (vector_required_alignment capabilities)-1)
    with (Z.ones (Z.log2 (vector_required_alignment capabilities)))
    by (rewrite Z.ones_equiv;unfold Z.pred;lia).
  rewrite Z.land_ones by apply Z.log2_nonneg.
  rewrite Z.mod_mod_divide by (apply normalized_vector_alignment_power_divides;split;[apply Z.log2_nonneg|exact Hfits]).
  reflexivity.
Qed.

Definition normalized_vector_wrapped_native_guard bits capabilities address index extent :=
  (0<=?index) && (4<=?extent) && (index<=?extent-4) &&
    normalized_vector_wrapped_alignment_guard bits capabilities address index.
Theorem normalized_vector_wrapped_native_guard_exact : forall bits capabilities address index extent,
  0<=bits -> vector_transport_capabilities_valid capabilities ->
  Z.log2 (vector_required_alignment capabilities)<=bits ->
  normalized_vector_wrapped_native_guard bits capabilities address index extent=
    normalized_vector_native_guard capabilities address index extent.
Proof.
  intros;unfold normalized_vector_wrapped_native_guard,normalized_vector_native_guard.
  rewrite normalized_vector_wrapped_alignment_exact by assumption;reflexivity.
Qed.
Theorem normalized_vector_wrapped_native_guard_sound : forall bits capabilities address index extent,
  0<=bits -> vector_transport_capabilities_valid capabilities ->
  Z.log2 (vector_required_alignment capabilities)<=bits ->
  normalized_vector_wrapped_native_guard bits capabilities address index extent=true ->
  0<=index /\ index+3<extent /\
  (address+4*index) mod vector_required_alignment capabilities=0.
Proof.
  intros bits capabilities address index extent Hbits Hcaps Hfits Hguard.
  rewrite normalized_vector_wrapped_native_guard_exact in Hguard by assumption.
  eapply normalized_vector_native_guard_sound;eassumption.
Qed.

Theorem normalized_vector_extent_subtraction_safe : forall iw extent,
  0<=extent<scalar_half iw Index -> signed_index_range iw (extent-4).
Proof.
  intros iw extent H;unfold signed_index_range.
  assert (Hhalf:4<=scalar_half iw Index) by (destruct iw;vm_compute;discriminate).
  lia.
Qed.

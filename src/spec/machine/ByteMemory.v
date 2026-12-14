(** * Byte allocations and typed accesses
    Allocation identity, address representation, and thread visibility are explicit.
    This module does not implement allocation instructions or a GPU scheduler. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding.
From Kcert.Spec.target Require Import HardwareArithmetic.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Inductive memory_domain :=
  | GlobalDomain
  | WorkgroupDomain (block : N)
  | PrivateDomain (block thread : N).

Record access_context := { context_block : N; context_thread : N }.

Record byte_memory_config := {
  config_byte_order : byte_order;
  config_address_width : memory_domain -> index_width;
  config_alignment : storage_width -> Z;
  (** The hardware model of the declared hardware arithmetic (#370). The
      source evaluator computes [fp32-exp-hw/v1] and [fp32-div-hw/v1] with it. *)
  config_hardware : fp32_hardware_functions;
}.

(** The configuration [cfg] with the hardware model [hw]. *)
Definition config_with_hardware (cfg : byte_memory_config) (hw : fp32_hardware_functions) : byte_memory_config :=
  {|config_byte_order:=config_byte_order cfg;config_address_width:=config_address_width cfg;
    config_alignment:=config_alignment cfg;config_hardware:=hw|}.

Definition address_capacity (cfg : byte_memory_config) (d : memory_domain) : Z :=
  scalar_modulus (config_address_width cfg d) Index.

Record byte_allocation := {
  allocation_domain : memory_domain;
  allocation_base : Z;
  allocation_size : Z;
  allocation_live : bool;
  allocation_readable : bool;
  allocation_writable : bool;
  allocation_cells : Z -> option Z;
}.

Definition byte_memory := nat -> option byte_allocation.

Definition domain_visible (ctx : access_context) (d : memory_domain) : Prop :=
  match d with
  | GlobalDomain => True
  | WorkgroupDomain b => b = context_block ctx
  | PrivateDomain b t => b = context_block ctx /\ t = context_thread ctx
  end.

Definition domain_visibleb (ctx : access_context) (d : memory_domain) : bool :=
  match d with
  | GlobalDomain => true
  | WorkgroupDomain b => N.eqb b (context_block ctx)
  | PrivateDomain b t => N.eqb b (context_block ctx) && N.eqb t (context_thread ctx)
  end.

Lemma domain_visibleb_spec : forall ctx d,
  domain_visibleb ctx d = true <-> domain_visible ctx d.
Proof.
  intros ctx [|b|b t]; cbn; try tauto; try apply N.eqb_eq.
  rewrite Bool.andb_true_iff, !N.eqb_eq. tauto.
Qed.

Definition allocation_valid (cfg : byte_memory_config) (a : byte_allocation) : Prop :=
  0 <= allocation_base a /\ 0 <= allocation_size a /\
  allocation_base a + allocation_size a <= address_capacity cfg (allocation_domain a).

Definition allocation_validb (cfg : byte_memory_config) (a : byte_allocation) : bool :=
  (0 <=? allocation_base a) && (0 <=? allocation_size a) &&
  (allocation_base a + allocation_size a <=? address_capacity cfg (allocation_domain a)).

Lemma allocation_validb_spec : forall cfg a,
  allocation_validb cfg a = true <-> allocation_valid cfg a.
Proof.
  intros. unfold allocation_validb, allocation_valid.
  rewrite !Bool.andb_true_iff, !Z.leb_le. tauto.
Qed.

Inductive access_mode := ReadAccess | WriteAccess.

Definition access_permission (mode : access_mode) (a : byte_allocation) : bool :=
  match mode with ReadAccess => allocation_readable a | WriteAccess => allocation_writable a end.

Definition byte_access_valid (cfg : byte_memory_config) (ctx : access_context)
    (mode : access_mode) (a : byte_allocation) (offset : Z) (w : storage_width) : Prop :=
  allocation_live a = true /\ domain_visible ctx (allocation_domain a) /\
  access_permission mode a = true /\ 0 <= offset /\
  offset + Z.of_nat (storage_bytes w) <= allocation_size a /\
  0 < config_alignment cfg w /\
  (allocation_base a + offset) mod config_alignment cfg w = 0.

Definition byte_access_check (cfg : byte_memory_config) (ctx : access_context)
    (mode : access_mode) (a : byte_allocation) (offset : Z) (w : storage_width) : bool :=
  allocation_live a && domain_visibleb ctx (allocation_domain a) && access_permission mode a &&
  (0 <=? offset) && (offset + Z.of_nat (storage_bytes w) <=? allocation_size a) &&
  (0 <? config_alignment cfg w) &&
  ((allocation_base a + offset) mod config_alignment cfg w =? 0).

Theorem byte_access_check_spec : forall cfg ctx mode a offset w,
  byte_access_check cfg ctx mode a offset w = true <-> byte_access_valid cfg ctx mode a offset w.
Proof.
  intros. unfold byte_access_check, byte_access_valid.
  rewrite !Bool.andb_true_iff, domain_visibleb_spec, !Z.leb_le, Z.ltb_lt, Z.eqb_eq. tauto.
Qed.

(** Distinct live allocation objects must not overlap in the same address domain.
    This is a caller-state premise, without an executable checker over the full map. *)
Definition allocations_disjoint (m : byte_memory) : Prop :=
  forall i j a b, i <> j -> m i = Some a -> m j = Some b ->
  allocation_live a = true -> allocation_live b = true ->
  allocation_domain a = allocation_domain b ->
  allocation_base a + allocation_size a <= allocation_base b \/
  allocation_base b + allocation_size b <= allocation_base a.

Definition replace_allocation (m : byte_memory) (id : nat) (a : byte_allocation) : byte_memory :=
  fun other => if Nat.eqb other id then Some a else m other.

Lemma replace_allocation_same : forall m id a, replace_allocation m id a id = Some a.
Proof. intros. unfold replace_allocation. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma replace_allocation_other : forall m id a other,
  other <> id -> replace_allocation m id a other = m other.
Proof.
  intros. unfold replace_allocation. apply Nat.eqb_neq in H. rewrite H. reflexivity.
Qed.

Definition with_cells (a : byte_allocation) (cells : Z -> option Z) : byte_allocation :=
  {| allocation_domain := allocation_domain a; allocation_base := allocation_base a;
     allocation_size := allocation_size a; allocation_live := allocation_live a;
     allocation_readable := allocation_readable a; allocation_writable := allocation_writable a;
     allocation_cells := cells |}.

Fixpoint read_bytes (cells : Z -> option Z) (offset : Z) (n : nat) : execution_outcome (list Z) :=
  match n with
  | O => Returned []
  | S rest =>
      match cells offset with
      | None => Undefined "uninitialized byte read"
      | Some b =>
          if byte_validb b then
            bind_execution (read_bytes cells (offset + 1) rest) (fun bs => Returned (b :: bs))
          else Unsupported "noncanonical byte state"
      end
  end.

Definition write_bytes (cells : Z -> option Z) (offset : Z) (bs : list Z) : Z -> option Z :=
  fun address =>
    if (offset <=? address) && (address <? offset + Z.of_nat (length bs)) then
      nth_error bs (Z.to_nat (address - offset))
    else cells address.

Theorem write_bytes_frame : forall cells offset bs address,
  address < offset \/ offset + Z.of_nat (length bs) <= address ->
  write_bytes cells offset bs address = cells address.
Proof.
  intros cells offset bs address H. unfold write_bytes.
  destruct ((offset <=? address) && (address <? offset + Z.of_nat (length bs))) eqn:E;
    [|reflexivity].
  apply Bool.andb_true_iff in E as [Hlo Hhi].
  apply Z.leb_le in Hlo. apply Z.ltb_lt in Hhi. destruct H; lia.
Qed.

Lemma write_bytes_at : forall cells offset bs i b,
  nth_error bs i = Some b -> write_bytes cells offset bs (offset + Z.of_nat i) = Some b.
Proof.
  intros cells offset bs i b H.
  assert (Hi : (i < length bs)%nat).
  { apply nth_error_Some. rewrite H. discriminate. }
  assert (E : (offset <=? offset + Z.of_nat i) &&
      (offset + Z.of_nat i <? offset + Z.of_nat (length bs)) = true).
  { apply Bool.andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; lia. }
  unfold write_bytes. rewrite E.
  replace (offset + Z.of_nat i - offset) with (Z.of_nat i) by ring.
  rewrite Nat2Z.id. exact H.
Qed.

Theorem read_bytes_valid : forall n cells offset bs,
  read_bytes cells offset n = Returned bs -> length bs = n /\ Forall byte_valid bs.
Proof.
  induction n as [|n IH]; intros cells offset bs H; cbn in H.
  - inversion H. split; [reflexivity|constructor].
  - destruct (cells offset) as [b|] eqn:Ec; [|discriminate].
    destruct (byte_validb b) eqn:Eb; [|discriminate].
    destruct (read_bytes cells (offset + 1) n) as [rest|r| |r|r] eqn:Er;
      cbn in H; try discriminate.
    inversion H; subst. destruct (IH cells (offset + 1) rest Er) as [Hlen Hvalid].
    split; [cbn; lia|]. constructor; [apply byte_validb_spec; exact Eb|exact Hvalid].
Qed.

Lemma read_bytes_from_lookup : forall bs cells offset,
  Forall byte_valid bs ->
  (forall i b, nth_error bs i = Some b -> cells (offset + Z.of_nat i) = Some b) ->
  read_bytes cells offset (length bs) = Returned bs.
Proof.
  induction bs as [|b bs IH]; intros cells offset Hvalid Hlookup; [reflexivity|].
  inversion Hvalid as [|b' bs' Hb Hbs]; subst.
  cbn. replace offset with (offset + Z.of_nat 0%nat) at 1 by lia.
  rewrite (Hlookup 0%nat b eq_refl). rewrite (proj2 (byte_validb_spec b) Hb).
  rewrite IH; [reflexivity|exact Hbs|].
  intros i x Hx. replace (offset + 1 + Z.of_nat i) with (offset + Z.of_nat (S i)) by lia.
  apply Hlookup. exact Hx.
Qed.

Theorem read_bytes_write_same : forall cells offset bs,
  Forall byte_valid bs -> read_bytes (write_bytes cells offset bs) offset (length bs) = Returned bs.
Proof.
  intros. apply read_bytes_from_lookup; [assumption|].
  intros. apply write_bytes_at. assumption.
Qed.

Theorem read_bytes_extensional : forall n cells1 cells2 offset,
  (forall address, offset <= address < offset + Z.of_nat n -> cells1 address = cells2 address) ->
  read_bytes cells1 offset n = read_bytes cells2 offset n.
Proof.
  induction n as [|n IH]; intros cells1 cells2 offset H; [reflexivity|].
  cbn. rewrite H by lia.
  destruct (cells2 offset) as [b|]; [|reflexivity].
  destruct (byte_validb b); [|reflexivity].
  rewrite (IH cells1 cells2 (offset + 1)); [reflexivity|].
  intros address Ha. apply H. lia.
Qed.

Theorem read_bytes_write_disjoint : forall n cells offset write_offset bs,
  offset + Z.of_nat n <= write_offset \/ write_offset + Z.of_nat (length bs) <= offset ->
  read_bytes (write_bytes cells write_offset bs) offset n = read_bytes cells offset n.
Proof.
  intros. apply read_bytes_extensional. intros address Ha.
  apply write_bytes_frame. destruct H; [left|right]; lia.
Qed.

Definition eval_byte_load (iw : index_width) (cfg : byte_memory_config) (ctx : access_context)
    (m : byte_memory) (id : nat) (offset : Z) (w : storage_width) : execution_outcome scalar_value :=
  match m id with
  | None => Undefined "unknown allocation"
  | Some a =>
      if allocation_validb cfg a then
        if byte_access_check cfg ctx ReadAccess a offset w then
          bind_execution (read_bytes (allocation_cells a) offset (storage_bytes w))
            (fun bs => Returned (make_bits iw (storage_type w) (decode_integer (config_byte_order cfg) bs)))
        else Undefined "invalid byte read"
      else Unsupported "invalid allocation metadata"
  end.

Definition eval_byte_store (iw : index_width) (cfg : byte_memory_config) (ctx : access_context)
    (m : byte_memory) (id : nat) (offset : Z) (w : storage_width) (v : scalar_value)
    : execution_outcome byte_memory :=
  match v with
  | Poison _ => Unsupported "poison storage is excluded from the baseline"
  | Bits t z =>
      if scalar_type_eqb t (storage_type w) && value_wfb iw v then
        match m id with
        | None => Undefined "unknown allocation"
        | Some a =>
            if allocation_validb cfg a then
              if byte_access_check cfg ctx WriteAccess a offset w then
                Returned (replace_allocation m id
                  (with_cells a (write_bytes (allocation_cells a) offset
                    (encode_integer (config_byte_order cfg) w z))))
              else Undefined "invalid byte write"
            else Unsupported "invalid allocation metadata"
        end
      else Unsupported "scalar store binding"
  end.

Theorem eval_byte_load_safe : forall iw cfg ctx m id offset w v,
  eval_byte_load iw cfg ctx m id offset w = Returned v ->
  exists a bs, m id = Some a /\ allocation_valid cfg a /\
    byte_access_valid cfg ctx ReadAccess a offset w /\
    read_bytes (allocation_cells a) offset (storage_bytes w) = Returned bs /\
    Forall byte_valid bs /\ value_type v = storage_type w /\ value_well_formed iw v.
Proof.
  intros iw cfg ctx m id offset w v H. unfold eval_byte_load in H.
  destruct (m id) as [a|] eqn:Ea; [|discriminate].
  destruct (allocation_validb cfg a) eqn:Evalid; [|discriminate].
  destruct (byte_access_check cfg ctx ReadAccess a offset w) eqn:Eaccess; [|discriminate].
  destruct (read_bytes (allocation_cells a) offset (storage_bytes w)) as [bs|r| |r|r] eqn:Ebytes;
    cbn in H; try discriminate.
  inversion H; subst. exists a, bs.
  pose proof (read_bytes_valid _ _ _ _ Ebytes) as [_ Hv].
  split; [reflexivity|].
  split; [apply allocation_validb_spec; exact Evalid|].
  split; [apply byte_access_check_spec; exact Eaccess|].
  split; [exact Ebytes|]. split; [exact Hv|].
  split; [reflexivity|apply make_bits_well_formed].
Qed.

Theorem eval_byte_store_safe : forall iw cfg ctx m id offset w v m',
  eval_byte_store iw cfg ctx m id offset w v = Returned m' ->
  exists a z, m id = Some a /\ v = Bits (storage_type w) z /\
    value_well_formed iw v /\ allocation_valid cfg a /\
    byte_access_valid cfg ctx WriteAccess a offset w.
Proof.
  intros iw cfg ctx m id offset w [t z|t] m' H; [|discriminate].
  unfold eval_byte_store in H.
  destruct (scalar_type_eqb t (storage_type w) && value_wfb iw (Bits t z)) eqn:Ebinding; [|discriminate].
  apply Bool.andb_true_iff in Ebinding as [Etype Ebits].
  apply scalar_type_eqb_spec in Etype. subst t.
  destruct (m id) as [a|] eqn:Ea; [|discriminate].
  destruct (allocation_validb cfg a) eqn:Ev; [|discriminate].
  destruct (byte_access_check cfg ctx WriteAccess a offset w) eqn:Eaccess; [|discriminate].
  exists a, z. split; [reflexivity|]. split; [reflexivity|].
  split; [apply value_wfb_spec; exact Ebits|].
  split; [apply allocation_validb_spec; exact Ev|].
  apply byte_access_check_spec. exact Eaccess.
Qed.

Theorem eval_byte_store_frame_other : forall iw cfg ctx m id offset w v m' other,
  eval_byte_store iw cfg ctx m id offset w v = Returned m' -> other <> id -> m' other = m other.
Proof.
  intros iw cfg ctx m id offset w [t z|t] m' other H Hneq; [|discriminate].
  unfold eval_byte_store in H.
  destruct (scalar_type_eqb t (storage_type w) && value_wfb iw (Bits t z)); [|discriminate].
  destruct (m id) as [a|]; [|discriminate].
  destruct (allocation_validb cfg a); [|discriminate].
  destruct (byte_access_check cfg ctx WriteAccess a offset w); [|discriminate].
  inversion H; subst. apply replace_allocation_other. exact Hneq.
Qed.

Theorem typed_store_load_roundtrip : forall iw cfg ctx m id a offset w z,
  m id = Some a -> allocation_validb cfg a = true ->
  byte_access_check cfg ctx WriteAccess a offset w = true ->
  byte_access_check cfg ctx ReadAccess a offset w = true ->
  value_well_formed iw (Bits (storage_type w) z) ->
  exists m', eval_byte_store iw cfg ctx m id offset w (Bits (storage_type w) z) = Returned m' /\
    eval_byte_load iw cfg ctx m' id offset w = Returned (Bits (storage_type w) z).
Proof.
  intros iw cfg ctx m id a offset w z Hm Hv Hw Hr Hz.
  exists (replace_allocation m id (with_cells a
    (write_bytes (allocation_cells a) offset (encode_integer (config_byte_order cfg) w z)))).
  split.
  - unfold eval_byte_store. rewrite (proj2 (scalar_type_eqb_spec _ _) eq_refl).
    rewrite (proj2 (value_wfb_spec _ _) Hz). cbn.
    rewrite Hm, Hv, Hw. reflexivity.
  - unfold eval_byte_load. rewrite replace_allocation_same.
    change ((if allocation_validb cfg a then
      if byte_access_check cfg ctx ReadAccess a offset w then
        bind_execution (read_bytes
          (write_bytes (allocation_cells a) offset (encode_integer (config_byte_order cfg) w z))
          offset (storage_bytes w))
          (fun bs => Returned (make_bits iw (storage_type w) (decode_integer (config_byte_order cfg) bs)))
      else Undefined "invalid byte read"
      else Unsupported "invalid allocation metadata") = Returned (Bits (storage_type w) z)).
    rewrite Hv, Hr.
    rewrite <- (encode_integer_length (config_byte_order cfg) w z).
    rewrite read_bytes_write_same by apply encode_integer_valid.
    cbn. rewrite (decode_encode_integer iw _ _ _ Hz).
    unfold make_bits. rewrite normalize_bits_small by exact Hz. reflexivity.
Qed.

(** * The shared-memory slot argument premise (KCert #1649 PR C, P3a; APPROVED as a launch precondition 2026-12-07)

    The claim. The staged kernel printer (analyses/staged/AsyncOpConsistency.v, [kernel_args] and
    [print_slot_def] / [print_mbar_def]) takes the shared-memory layout as unchecked kernel arguments: slot [s] is
    the pointer [%kc_smem_base + s * %kc_slot_bytes] (an [llvm.getelementptr] of [i8]) and mbarrier [m] is the
    pointer [%kc_mbar_base + 8 m] (an [llvm.getelementptr] of [i64]). The premise states that every launch of such
    a kernel passes values that describe the machine's layout [l] ([smem_layout]: [sl_slots] slots of modelled
    sizes [sl_slot_size s] and [sl_mbars] mbarriers) inside the launch's shared memory:
    - [0 <= %kc_smem_base], every modelled slot size is in [[0, %kc_slot_bytes]], and the [sl_slots] slots lie in
      the launch's shared memory, so distinct slots are disjoint byte ranges ([ptx_smem_slots_disjoint]);
    - [%kc_mbar_base] is 8-byte aligned, the [sl_mbars] mbarriers lie in the launch's shared memory, and the
      mbarrier area does not overlap the slot area ([ptx_smem_slot_mbar_disjoint]).
    The wgmma descriptors' agreement with these pointers is the separate premise [ptx_wgmma_desc_agreement]
    (spec/target/PtxWgmmaDescriptor.v).

    This is a premise on the launch (the runtime glue that allocates dynamic shared memory and passes the
    arguments), not on an instruction. [launch a] is the observation "a launch of the kernel passed the argument
    values [a], in a CTA with [ka_smem_size a] bytes of shared memory". It is a parameter of the theorems that use
    the premise, never an axiom.

    Status: APPROVED as a launch precondition by the maintainer, 2026-12-07 (#1649). Unchecked until the launch glue
    checks these arguments. *)
From Stdlib Require Import ZArith.ZArith Lia.
Open Scope Z_scope.

(** ** The kernel arguments and the modelled layout *)
(** [%kc_smem_base], [%kc_slot_bytes], [%kc_desc_base], [%kc_desc_stride], [%kc_mbar_base] (shared-window byte
    offsets and [i64] values), and the CTA's shared-memory size. *)
Record smem_kernel_args := mk_smem_kernel_args {
  ka_smem_base : Z; ka_slot_bytes : Z; ka_desc_base : Z; ka_desc_stride : Z; ka_mbar_base : Z; ka_smem_size : Z
}.
(** The machine's layout: the number of slot ids, the modelled byte size of each, the number of mbarriers. *)
Record smem_layout := mk_smem_layout { sl_slots : nat; sl_slot_size : nat -> Z; sl_mbars : nat }.

Definition slot_address (a : smem_kernel_args) (s : nat) : Z := ka_smem_base a + Z.of_nat s * ka_slot_bytes a.
Definition mbar_address (a : smem_kernel_args) (m : nat) : Z := ka_mbar_base a + 8 * Z.of_nat m.
(** Byte [x] is in slot [s] / mbarrier [m]. *)
Definition in_slot (l : smem_layout) (a : smem_kernel_args) (s : nat) (x : Z) : Prop :=
  slot_address a s <= x < slot_address a s + sl_slot_size l s.
Definition in_mbar (a : smem_kernel_args) (m : nat) (x : Z) : Prop := mbar_address a m <= x < mbar_address a m + 8.

(** ** The premise *)
Definition ptx_smem_slot_args (l : smem_layout) (launch : smem_kernel_args -> Prop) : Prop :=
  forall a, launch a ->
    0 <= ka_smem_base a /\
    (forall s, (s < sl_slots l)%nat -> 0 <= sl_slot_size l s <= ka_slot_bytes a) /\
    ka_smem_base a + Z.of_nat (sl_slots l) * ka_slot_bytes a <= ka_smem_size a /\
    0 <= ka_mbar_base a /\ ka_mbar_base a mod 8 = 0 /\
    mbar_address a (sl_mbars l) <= ka_smem_size a /\
    (ka_smem_base a + Z.of_nat (sl_slots l) * ka_slot_bytes a <= ka_mbar_base a \/
     mbar_address a (sl_mbars l) <= ka_smem_base a).
(** The h100@v0 instance: APPROVED as a launch precondition 2026-12-07 (#1649). *)
Definition h100_ptx_smem_slot_args (l : smem_layout) (launch : smem_kernel_args -> Prop) : Prop :=
  ptx_smem_slot_args l launch.
(** The a100@v0 instance (the cp.async ring): APPROVED as a launch precondition 2026-12-07 (#1649). *)
Definition a100_ptx_smem_slot_args (l : smem_layout) (launch : smem_kernel_args -> Prop) : Prop :=
  ptx_smem_slot_args l launch.

(** ** Facts of the model *)
(** Distinct slots are disjoint byte ranges. *)
Theorem ptx_smem_slots_disjoint : forall l launch, ptx_smem_slot_args l launch ->
  forall a s1 s2 x, launch a -> (s1 < sl_slots l)%nat -> (s2 < sl_slots l)%nat -> s1 <> s2 ->
  in_slot l a s1 x -> ~ in_slot l a s2 x.
Proof.
  intros l launch Premise a s1 s2 x Ha H1 H2 Hne In1 In2.
  destruct (Premise a Ha) as (_ & Hsize & _).
  pose proof (Hsize s1 H1) as S1. pose proof (Hsize s2 H2) as S2.
  unfold in_slot, slot_address in *.
  destruct (Nat.lt_ge_cases s1 s2) as [Hlt|Hge].
  - assert (Z.of_nat s1 + 1 <= Z.of_nat s2) by lia.
    assert ((Z.of_nat s1 + 1) * ka_slot_bytes a <= Z.of_nat s2 * ka_slot_bytes a)
      by (apply Z.mul_le_mono_nonneg_r; lia). lia.
  - assert (Z.of_nat s2 + 1 <= Z.of_nat s1) by lia.
    assert ((Z.of_nat s2 + 1) * ka_slot_bytes a <= Z.of_nat s1 * ka_slot_bytes a)
      by (apply Z.mul_le_mono_nonneg_r; lia). lia.
Qed.

(** No slot overlaps an mbarrier. *)
Theorem ptx_smem_slot_mbar_disjoint : forall l launch, ptx_smem_slot_args l launch ->
  forall a s m x, launch a -> (s < sl_slots l)%nat -> (m < sl_mbars l)%nat ->
  in_slot l a s x -> ~ in_mbar a m x.
Proof.
  intros l launch Premise a s m x Ha Hs Hm Ins Inm.
  destruct (Premise a Ha) as (Hb & Hsize & _ & _ & _ & _ & Hsep).
  pose proof (Hsize s Hs) as S. unfold in_slot, in_mbar, slot_address, mbar_address in *.
  assert ((Z.of_nat s + 1) * ka_slot_bytes a <= Z.of_nat (sl_slots l) * ka_slot_bytes a)
    by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (0 <= Z.of_nat s * ka_slot_bytes a) by (apply Z.mul_nonneg_nonneg; lia).
  lia.
Qed.

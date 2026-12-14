(** * The wgmma descriptor / pointer agreement premise (KCert #1649 PR C, P3b; APPROVED 2026-12-07)

    The claim. The staged kernel printer (analyses/staged/AsyncOpConsistency.v, [print_slot_def] with [desc =
    true]) computes the 64-bit [wgmma] matrix descriptor of slot [s] as [%kc_desc_base + s * %kc_desc_stride]
    (an [arith.addi] / [arith.muli] of [i64] kernel arguments), while the machine names the slot by its pointer
    [%kc_smem_base + s * %kc_slot_bytes]. The premise states that for every launch, and every slot [s] of the
    machine's layout, the shared-memory byte address at which [wgmma.mma_async] starts reading the operand tile
    of the descriptor of slot [s] is the pointer of slot [s]: the descriptor addresses the same buffer / stage
    slot as the pointer the machine names. Under the slot premise [ptx_smem_slot_args]
    (spec/target/PtxSmemSlots.v) it therefore starts inside slot [s] and inside no other slot
    ([ptx_wgmma_desc_reads_slot]).

    It covers the start address only: the descriptor's leading and stride byte offsets and swizzle mode (the other
    fields of [%kc_desc_base]) and the tile's extent are not stated here. It is a premise on the launch glue (that
    [%kc_desc_base] encodes [%kc_smem_base] and [%kc_desc_stride] encodes [%kc_slot_bytes]) and on the device's
    decoding of the descriptor's start-address field. [launch] is the launch observation of
    spec/target/PtxSmemSlots.v; [desc_start d] is the byte address at which the device starts reading for the
    descriptor value [d]. Both are parameters of the theorems that use the premise, never axioms.

    Status: APPROVED by the maintainer, 2026-12-07 (#1649). Validated by litmus on GH200, start address only (368
    launches, 0 wrong; both shifted-descriptor controls detected 336 of 336 times), with descriptors the test builds
    itself. Record: docs/validation/async_ptx_premises. *)
From Stdlib Require Import ZArith.ZArith Lia.
From Kcert.Spec.target Require Import PtxSmemSlots.
Open Scope Z_scope.

(** The printed descriptor of slot [s]. *)
Definition slot_descriptor (a : smem_kernel_args) (s : nat) : Z := ka_desc_base a + Z.of_nat s * ka_desc_stride a.

(** ** The premise *)
Definition ptx_wgmma_desc_agreement (l : smem_layout) (launch : smem_kernel_args -> Prop) (desc_start : Z -> Z)
  : Prop :=
  forall a, launch a -> forall s, (s < sl_slots l)%nat -> desc_start (slot_descriptor a s) = slot_address a s.
(** The h100@v0 instance: APPROVED 2026-12-07 (#1649). *)
Definition h100_ptx_wgmma_desc_agreement (l : smem_layout) (launch : smem_kernel_args -> Prop) (desc_start : Z -> Z)
  : Prop := ptx_wgmma_desc_agreement l launch desc_start.

(** ** Facts of the model
    The descriptor of a slot of positive modelled size starts inside that slot and inside no other. *)
Theorem ptx_wgmma_desc_reads_slot : forall l launch desc_start,
  ptx_smem_slot_args l launch -> ptx_wgmma_desc_agreement l launch desc_start ->
  forall a s, launch a -> (s < sl_slots l)%nat -> 0 < sl_slot_size l s ->
  desc_start (slot_descriptor a s) = slot_address a s /\
  in_slot l a s (desc_start (slot_descriptor a s)) /\
  forall s', (s' < sl_slots l)%nat -> s' <> s -> ~ in_slot l a s' (desc_start (slot_descriptor a s)).
Proof.
  intros l launch desc_start Slots Agree a s Ha Hs Hpos.
  pose proof (Agree a Ha s Hs) as E.
  assert (Hin : in_slot l a s (desc_start (slot_descriptor a s))) by (rewrite E; unfold in_slot; lia).
  split; [exact E|]. split; [exact Hin|].
  intros s' Hs' Hne Hin'. exact (ptx_smem_slots_disjoint l launch Slots a s s' _ Ha Hs Hs' (not_eq_sym Hne) Hin Hin').
Qed.

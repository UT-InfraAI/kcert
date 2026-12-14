(** * The TMA bulk tensor store premise of h100@v0 (adopted 2026-11-15; litmus passed 2026-11-16)

    A bulk tensor store ([cp.async.bulk.tensor.3d.global.shared::cta.tile.bulk_group]) copies a rank-3 box of a
    shared-memory buffer to a global tensor through a tensor map. A kernel that reuses one buffer for a sequence of
    stores runs this protocol for each store, its epoch:
    - the threads write the buffer with generic stores, fence to the async proxy
      ([fence.proxy.async.shared::cta]) and meet at a barrier;
    - one thread issues the store and commits it ([cp.async.bulk.commit_group]);
    - before the next epoch's writes, that thread waits for the store's shared-memory reads
      ([cp.async.bulk.wait_group.read 0]) and the threads meet at a barrier;
    - before the block exits, that thread waits for every store ([cp.async.bulk.wait_group 0]).

    The premise is about what such a sequence of epochs leaves in global memory. It bundles three hardware
    statements of the PTX ISA documentation (docs/TARGET_PROFILES.md, docs/validation/h100_device_premises/:
    litmus passed 2026-11-16 with 16 protocol runs and 0 failures, though negative controls did not fail; 8 GH200
    legacy conv bulk-store records also passed in Vista job 1172901):
    - reads before reuse: a store issued in an epoch has finished reading the buffer before the next epoch's generic
      writes to it, after [wait_group.read] and the barrier, so it stores the words its epoch wrote;
    - completion at exit: every store is complete in global memory when the kernel has exited, after
      [wait_group 0];
    - clipping: a box element outside the tensor map's extents is not written.

    [device prog init final] is the device's behaviour: a run of the epochs [prog] from the global words [init]
    may end with the global words [final]. It is a parameter of the theorems that use the premise, never an axiom.
    The model has no notion of time: the premise states the result. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
Import ListNotations.
Open Scope nat_scope.

(** A rank-3 box: origin [(o0, o1, o2)], box extents [(d0, d1, d2)] and tensor extents [(n0, n1, n2)]. Tensor
    element [(i0, i1, i2)] is global word [i0 + n0*(i1 + n1*i2)] (a packed tensor, as the map's strides give it);
    box element [(e0, e1, e2)] is buffer word [e0 + d0*(e1 + d1*e2)] (the non-swizzled tile layout). *)
Record bulk_box := {
  bb_o0:nat; bb_o1:nat; bb_o2:nat;
  bb_d0:nat; bb_d1:nat; bb_d2:nat;
  bb_n0:nat; bb_n1:nat; bb_n2:nat}.
(** An epoch: its box and the buffer words its threads wrote before the issue. *)
Record bulk_epoch := {be_box:bulk_box; be_buffer:nat->Z}.

Definition bulk_inside (o d i:nat) : bool := Nat.leb o i && Nat.ltb (i-o) d.
(** The word an epoch stores at global word [gw], if any: the box element at that tensor element, when the element
    is inside the tensor and inside the box. Elements outside the tensor are not tensor words: clipping. *)
Definition bulk_epoch_value (ep:bulk_epoch) (gw:nat) : option Z :=
  let b:=be_box ep in
  let i0:=gw mod bb_n0 b in
  let i1:=(gw/bb_n0 b) mod bb_n1 b in
  let i2:=gw/(bb_n0 b*bb_n1 b) in
  if Nat.ltb gw (bb_n0 b*bb_n1 b*bb_n2 b) && bulk_inside (bb_o0 b) (bb_d0 b) i0 &&
     bulk_inside (bb_o1 b) (bb_d1 b) i1 && bulk_inside (bb_o2 b) (bb_d2 b) i2
  then Some (be_buffer ep ((i0-bb_o0 b)+bb_d0 b*((i1-bb_o1 b)+bb_d1 b*(i2-bb_o2 b)))) else None.
(** The word a sequence of epochs stores at [gw]: the last epoch's that stores there. *)
Definition bulk_stored (prog:list bulk_epoch) (gw:nat) : option Z :=
  fold_left (fun acc ep=>match bulk_epoch_value ep gw with Some v=>Some v | None=>acc end) prog None.

(** ** The premise
    Reads before reuse and completion at exit: every stored word is in global memory at exit, as its epoch wrote it. *)
Definition bulk_store_lands (device:list bulk_epoch->(nat->Z)->(nat->Z)->Prop) : Prop :=
  forall prog init final,device prog init final -> forall gw v,bulk_stored prog gw=Some v -> final gw=v.
(** Clipping: a word no epoch stores is unchanged. *)
Definition bulk_store_clips (device:list bulk_epoch->(nat->Z)->(nat->Z)->Prop) : Prop :=
  forall prog init final,device prog init final -> forall gw,bulk_stored prog gw=None -> final gw=init gw.
Definition tma_bulk_store_conformance device : Prop := bulk_store_lands device /\ bulk_store_clips device.
(** The h100@v0 instance: adopted 2026-11-15; litmus passed 2026-11-16 (docs/TARGET_PROFILES.md). *)
Definition h100_tma_bulk_store_conformance device : Prop := tma_bulk_store_conformance device.

(** ** Facts of the model (no premise) *)
Lemma bulk_stored_some : forall prog gw v,bulk_stored prog gw=Some v ->
  exists ep,In ep prog /\ bulk_epoch_value ep gw=Some v.
Proof.
  intros prog gw v;unfold bulk_stored.
  assert (General:forall acc,fold_left (fun acc ep=>match bulk_epoch_value ep gw with Some v=>Some v | None=>acc end)
    prog acc=Some v -> acc=Some v \/ exists ep,In ep prog /\ bulk_epoch_value ep gw=Some v).
  { induction prog as [|ep rest IH];intros acc Fold;cbn in Fold;[left;exact Fold|].
    destruct (IH _ Fold) as [Acc|(ep'&In'&Value)].
    - destruct (bulk_epoch_value ep gw) eqn:E.
      + right;exists ep;split;[left;reflexivity|congruence].
      + left;exact Acc.
    - right;exists ep';split;[right;exact In'|exact Value]. }
  intros Fold;destruct (General None Fold) as [Bad|Found];[discriminate|exact Found].
Qed.

(** Under the premise every global word at exit is either unchanged or a word some epoch stored there. *)
Theorem tma_bulk_store_final : forall device,tma_bulk_store_conformance device ->
  forall prog init final,device prog init final -> forall gw,
    final gw=init gw /\ bulk_stored prog gw=None \/
    exists ep v,In ep prog /\ bulk_epoch_value ep gw=Some v /\ final gw=v.
Proof.
  intros device (Lands&Clips) prog init final Run gw.
  destruct (bulk_stored prog gw) as [v|] eqn:Stored.
  - right;destruct (bulk_stored_some prog gw v Stored) as (ep&Member&Value).
    exists ep,v;split;[exact Member|split;[exact Value|exact (Lands prog init final Run gw v Stored)]].
  - left;split;[exact (Clips prog init final Run gw Stored)|reflexivity].
Qed.

(** * Hopper Dynamic TMA Descriptor Mutation ([tensormap.replace]) Spec (sm_90a)
    Minimal TCB target specification (zero proofs, zero axioms) for PTX ISA 8.5
    [tensormap.replace.tile.{global_address,global_dim,global_stride,box_dim,
     element_stride,swizzle_mode}.shared::cta.b1024.{b64,b32}],
    [tensormap.cp_fenceproxy.global.shared::cta.tensormap::generic.release.gpu.sync.aligned],
    and the uni-directional 2-stage [fence.proxy.tensormap::generic.{release,acquire}.gpu].
    Derived proofs, witnesses, and negative controls live in
    [Kcert.Analyses.staged.TmaTensormapReplaceTheory]. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat Lists.List Strings.String.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Mutable Fields, PTX Instructions, and 128B Tensor Map Descriptor *)

Inductive tensormap_field : Type :=
| TmGlobalAddress | TmGlobalDim (axis : nat) | TmGlobalStride (axis : nat)
| TmBoxDim (axis : nat) | TmElementStride (axis : nat) | TmSwizzleMode.

Definition tensormap_replace_instruction (f : tensormap_field) : string :=
  match f with
  | TmGlobalAddress => "tensormap.replace.tile.global_address.shared::cta.b1024.b64"%string
  | TmGlobalDim _ => "tensormap.replace.tile.global_dim.shared::cta.b1024.b32"%string
  | TmGlobalStride _ => "tensormap.replace.tile.global_stride.shared::cta.b1024.b64"%string
  | TmBoxDim _ => "tensormap.replace.tile.box_dim.shared::cta.b1024.b32"%string
  | TmElementStride _ => "tensormap.replace.tile.element_stride.shared::cta.b1024.b32"%string
  | TmSwizzleMode => "tensormap.replace.tile.swizzle_mode.shared::cta.b1024.b32"%string
  end.

Definition tensormap_cp_fenceproxy_instruction : string :=
  "tensormap.cp_fenceproxy.global.shared::cta.tensormap::generic.release.gpu.sync.aligned"%string.
Definition tensormap_fence_proxy_release_instruction : string :=
  "fence.proxy.tensormap::generic.release.gpu"%string.
Definition tensormap_fence_proxy_acquire_instruction : string :=
  "fence.proxy.tensormap::generic.acquire.gpu"%string.

Record tma_tensormap_desc : Type := mk_tma_tensormap_desc {
  tm_global_addr : Z; tm_global_dim : nat -> Z; tm_global_stride : nat -> Z;
  tm_box_dim : nat -> Z; tm_elem_stride : nat -> Z; tm_swizzle_mode : Z
}.

Definition tma_axis_validb (d : tma_tensormap_desc) (a : nat) : bool :=
  (0 <? tm_global_dim d a) &&
  (0 <=? tm_global_stride d a) && (tm_global_stride d a mod 16 =? 0) &&
  (0 <? tm_box_dim d a) && (tm_box_dim d a <=? 256) &&
  (0 <? tm_elem_stride d a) && (tm_elem_stride d a <=? 8).

Definition tma_tensormap_desc_validb (d : tma_tensormap_desc) : bool :=
  (0 <=? tm_global_addr d) && (tm_global_addr d mod 16 =? 0) &&
  (0 <=? tm_swizzle_mode d) && (tm_swizzle_mode d <? 4) &&
  tma_axis_validb d 0%nat && tma_axis_validb d 1%nat &&
  tma_axis_validb d 2%nat && tma_axis_validb d 3%nat && tma_axis_validb d 4%nat.

Definition tensormap_update_desc (d : tma_tensormap_desc) (f : tensormap_field) (val : Z) : tma_tensormap_desc :=
  let upd (g : nat -> Z) (a : nat) (i : nat) := if Nat.eqb i a then val else g i in
  match f with
  | TmGlobalAddress => mk_tma_tensormap_desc val (tm_global_dim d) (tm_global_stride d) (tm_box_dim d) (tm_elem_stride d) (tm_swizzle_mode d)
  | TmGlobalDim a => mk_tma_tensormap_desc (tm_global_addr d) (upd (tm_global_dim d) a) (tm_global_stride d) (tm_box_dim d) (tm_elem_stride d) (tm_swizzle_mode d)
  | TmGlobalStride a => mk_tma_tensormap_desc (tm_global_addr d) (tm_global_dim d) (upd (tm_global_stride d) a) (tm_box_dim d) (tm_elem_stride d) (tm_swizzle_mode d)
  | TmBoxDim a => mk_tma_tensormap_desc (tm_global_addr d) (tm_global_dim d) (tm_global_stride d) (upd (tm_box_dim d) a) (tm_elem_stride d) (tm_swizzle_mode d)
  | TmElementStride a => mk_tma_tensormap_desc (tm_global_addr d) (tm_global_dim d) (tm_global_stride d) (tm_box_dim d) (upd (tm_elem_stride d) a) (tm_swizzle_mode d)
  | TmSwizzleMode => mk_tma_tensormap_desc (tm_global_addr d) (tm_global_dim d) (tm_global_stride d) (tm_box_dim d) (tm_elem_stride d) val
  end.

(** ** 2. 64B/128B Aligned 128B Tensor Map Slot & 3-Stage Proxy/Epoch State Machine *)

Record tma_tensormap_slot : Type := mk_tma_tensormap_slot { tmslot_addr : Z; tmslot_bytes : Z }.

Definition tma_tensormap_slot_validb (s : tma_tensormap_slot) : bool :=
  (0 <=? tmslot_addr s) && (tmslot_addr s mod 64 =? 0) && (tmslot_bytes s =? 128).

Definition tma_tensormap_slot_128b_alignedb (s : tma_tensormap_slot) : bool :=
  tma_tensormap_slot_validb s && (tmslot_addr s mod 128 =? 0).

Inductive tensormap_op : Type :=
| OpTensormapReplace (f : tensormap_field) (val : Z)
| OpCpFenceproxy | OpFenceProxyRelease | OpFenceProxyAcquire
| OpTmaLoadIssue | OpMbarrierDrain.

Record tma_tensormap_state : Type := mk_tma_tensormap_state {
  tms_slot : tma_tensormap_slot; tms_generic_desc : tma_tensormap_desc;
  tms_released_desc : tma_tensormap_desc; tms_tma_desc : tma_tensormap_desc;
  tms_generic_epoch : nat; tms_released_epoch : nat; tms_tma_epoch : nat;
  tms_inflight : nat; tms_raced : bool; tms_observed_loads : list tma_tensormap_desc
}.

Definition tensormap_init (slot : tma_tensormap_slot) (d0 : tma_tensormap_desc) : tma_tensormap_state :=
  mk_tma_tensormap_state slot d0 d0 d0 0%nat 0%nat 0%nat 0%nat false nil.

Definition tensormap_step (st : tma_tensormap_state) (op : tensormap_op) : tma_tensormap_state :=
  match op with
  | OpTensormapReplace f val =>
      let inflight_race := negb (Nat.eqb (tms_inflight st) 0%nat) in
      mk_tma_tensormap_state (tms_slot st)
        (tensormap_update_desc (tms_generic_desc st) f val)
        (tms_released_desc st) (tms_tma_desc st)
        (S (tms_generic_epoch st)) (tms_released_epoch st) (tms_tma_epoch st)
        (tms_inflight st) (orb (tms_raced st) inflight_race) (tms_observed_loads st)
  | OpCpFenceproxy =>
      let inflight_race := negb (Nat.eqb (tms_inflight st) 0%nat) in
      let align_err := negb (tma_tensormap_slot_128b_alignedb (tms_slot st)) in
      mk_tma_tensormap_state (tms_slot st) (tms_generic_desc st)
        (tms_generic_desc st) (tms_tma_desc st)
        (tms_generic_epoch st) (tms_generic_epoch st) (tms_tma_epoch st)
        (tms_inflight st) (orb (tms_raced st) (orb inflight_race align_err)) (tms_observed_loads st)
  | OpFenceProxyRelease =>
      let inflight_race := negb (Nat.eqb (tms_inflight st) 0%nat) in
      mk_tma_tensormap_state (tms_slot st) (tms_generic_desc st)
        (tms_generic_desc st) (tms_tma_desc st)
        (tms_generic_epoch st) (tms_generic_epoch st) (tms_tma_epoch st)
        (tms_inflight st) (orb (tms_raced st) inflight_race) (tms_observed_loads st)
  | OpFenceProxyAcquire =>
      mk_tma_tensormap_state (tms_slot st) (tms_generic_desc st)
        (tms_released_desc st) (tms_released_desc st)
        (tms_generic_epoch st) (tms_released_epoch st) (tms_released_epoch st)
        (tms_inflight st) (tms_raced st) (tms_observed_loads st)
  | OpTmaLoadIssue =>
      let proxy_race := negb (Nat.eqb (tms_tma_epoch st) (tms_generic_epoch st)) in
      let desc_invalid := negb (tma_tensormap_desc_validb (tms_tma_desc st)) in
      mk_tma_tensormap_state (tms_slot st) (tms_generic_desc st)
        (tms_released_desc st) (tms_tma_desc st)
        (tms_generic_epoch st) (tms_released_epoch st) (tms_tma_epoch st)
        (S (tms_inflight st)) (orb (tms_raced st) (orb proxy_race desc_invalid))
        (tms_observed_loads st ++ [tms_tma_desc st])
  | OpMbarrierDrain =>
      mk_tma_tensormap_state (tms_slot st) (tms_generic_desc st)
        (tms_released_desc st) (tms_tma_desc st)
        (tms_generic_epoch st) (tms_released_epoch st) (tms_tma_epoch st)
        0%nat (tms_raced st) (tms_observed_loads st)
  end.

Fixpoint tensormap_exec (st : tma_tensormap_state) (ops : list tensormap_op) : tma_tensormap_state :=
  match ops with nil => st | op :: rest => tensormap_exec (tensormap_step st op) rest end.

(** ** 3. Conditional Hopper Conformance Premise (zero axioms) *)

Definition tensormap_trace_validb (slot : tma_tensormap_slot) (d0 : tma_tensormap_desc)
    (ops : list tensormap_op) : bool :=
  let final := tensormap_exec (tensormap_init slot d0) ops in
  tma_tensormap_slot_validb slot && tma_tensormap_desc_validb d0 &&
  negb (tms_raced final) && tma_tensormap_desc_validb (tms_tma_desc final).

Definition tma_box_payload (gmem : Z -> Z) (d : tma_tensormap_desc) (off : Z) : Z :=
  gmem (tm_global_addr d + off).

Definition tma_tensormap_device : Type :=
  tma_tensormap_slot -> tma_tensormap_desc -> list tensormap_op -> (Z -> Z) -> (nat -> Z -> Z) -> Prop.

Definition h100_tensormap_replace_conformance (device : tma_tensormap_device) : Prop :=
  forall slot d0 ops gmem smem_tiles,
    tensormap_trace_validb slot d0 ops = true ->
    device slot d0 ops gmem smem_tiles ->
    let final := tensormap_exec (tensormap_init slot d0) ops in
    forall load_idx d_used,
      nth_error (tms_observed_loads final) load_idx = Some d_used ->
      forall off, 0 <= off < tm_box_dim d_used 0%nat ->
        smem_tiles load_idx off = tma_box_payload gmem d_used off.

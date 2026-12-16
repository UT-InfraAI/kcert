(** * PTX [redux.sync.{add,min,max}.{s32,u32}] specification (PTX ISA 7.0+, sm_80 & sm_90a)

    Minimal ISA specification and conditional device premises for warp-wide
    integer reduction [redux.sync.{add,min,max}.{s32,u32} d, a, 0xffffffff].
    Derived algebra, reduction-tree order-independence, and uniformity proofs
    live in [Kcert.Analyses.integer.ReduxSyncTheory]. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
Import ListNotations.
Open Scope Z_scope.

(** ** 32-bit unsigned and two's-complement signed encodings *)

Definition u32_modulus : Z := 4294967296.
Definition s32_half : Z := 2147483648.

Definition u32_wrap (x : Z) : Z := x mod u32_modulus.

Definition s32_of_u32 (x : Z) : Z :=
  let u := u32_wrap x in
  if u <? s32_half then u else u - u32_modulus.

(** ** [redux.sync] operations *)

Inductive redux_op : Type :=
| ReduxAdd
| ReduxMinS32
| ReduxMaxS32
| ReduxMinU32
| ReduxMaxU32.

Definition redux_binop (op : redux_op) (a b : Z) : Z :=
  match op with
  | ReduxAdd    => u32_wrap (a + b)
  | ReduxMinS32 => u32_wrap (Z.min (s32_of_u32 a) (s32_of_u32 b))
  | ReduxMaxS32 => u32_wrap (Z.max (s32_of_u32 a) (s32_of_u32 b))
  | ReduxMinU32 => Z.min (u32_wrap a) (u32_wrap b)
  | ReduxMaxU32 => Z.max (u32_wrap a) (u32_wrap b)
  end.

(** ** Sequential warp fold *)

Definition redux_fold_lanes (op : redux_op) (words : nat -> Z) (lanes : list nat) : Z :=
  match lanes with
  | [] => 0
  | l0 :: rest =>
      fold_left (fun acc l => redux_binop op acc (words l)) rest (u32_wrap (words l0))
  end.

Definition redux_warp_eval (op : redux_op) (words : nat -> Z) : Z :=
  redux_fold_lanes op words (seq 0 32).

(** ** Conditional device premises (zero axioms) *)

Record redux_call : Type := mk_redux_call {
  rdx_present : nat -> bool; rdx_mask : Z; rdx_op : redux_op; rdx_words : nat -> Z
}.

Definition redux_device : Type := redux_call -> nat -> option Z.

Definition redux_full_call (op : redux_op) (words : nat -> Z) : redux_call :=
  mk_redux_call (fun lane => Nat.ltb lane 32) 4294967295 op words.

Definition redux_sync_conformance (device : redux_device) : Prop :=
  forall op words lane,
    (lane < 32)%nat ->
    device (redux_full_call op words) lane = Some (redux_warp_eval op words).

(** The a100@v0 (sm_80) conditional device premise for [redux.sync.{add,min,max}.{s32,u32}]. *)
Definition a100_redux_sync_conformance (device : redux_device) : Prop :=
  redux_sync_conformance device.

(** The h100@v0 (sm_90a) conditional device premise for [redux.sync.{add,min,max}.{s32,u32}]. *)
Definition h100_redux_sync_conformance (device : redux_device) : Prop :=
  redux_sync_conformance device.

(** * PTX packed [f16x2] / [bf16x2] SIMD ALU specification (PTX ISA 8.x, sm_80 & sm_90a)

    Minimal target-level ISA specification and conditional hardware conformance
    premises for packed 32-bit half2 ([f16x2]) and bfloat16x2 ([bf16x2]) ALU
    instructions. On [sm_80], all [f16x2] operations and [bf16x2] [fma]/[max]/[min]
    are supported, while [add.rn.bf16x2], [sub.rn.bf16x2], [mul.rn.bf16x2], and
    [tanh.approx.bf16x2] require [sm_90]+ (PTX ISA 7.8+, gated to ["sm_90a"]
    under KCert's Hopper profile and verified via [ptxas]).
    Derived pack/unpack laws, lane-independence proofs, and scalar equivalence
    theorems live in [Kcert.Analyses.staged.PackedFp16AluTheory]. *)
From Stdlib Require Import ZArith.ZArith Strings.String Bool.Bool Arith.PeanoNat.
Open Scope Z_scope.

(** ** Packed 16-bit formats and operations *)

Inductive packed_fp16_fmt : Type :=
| PackedF16
| PackedBF16.

Inductive packed_fp16_op : Type :=
| PackedAdd
| PackedSub
| PackedMul
| PackedFma
| PackedMax
| PackedMin
| PackedTanhApprox.

Definition packed_fp16_op_arity (op : packed_fp16_op) : nat :=
  match op with
  | PackedTanhApprox => 1%nat
  | PackedFma => 3%nat
  | PackedAdd | PackedSub | PackedMul | PackedMax | PackedMin => 2%nat
  end.

Definition packed_fp16_fmt_suffix (fmt : packed_fp16_fmt) : string :=
  match fmt with PackedF16 => "f16" | PackedBF16 => "bf16" end.

Definition ptx_packed_fp16_mnemonic (fmt : packed_fp16_fmt) (op : packed_fp16_op) : string :=
  let s := packed_fp16_fmt_suffix fmt in
  match op with
  | PackedAdd => ("add.rn." ++ s ++ "x2")%string
  | PackedSub => ("sub.rn." ++ s ++ "x2")%string
  | PackedMul => ("mul.rn." ++ s ++ "x2")%string
  | PackedFma => ("fma.rn." ++ s ++ "x2")%string
  | PackedMax => ("max." ++ s ++ "x2")%string
  | PackedMin => ("min." ++ s ++ "x2")%string
  | PackedTanhApprox => ("tanh.approx." ++ s ++ "x2")%string
  end.

Definition ptx_scalar_fp16_mnemonic (fmt : packed_fp16_fmt) (op : packed_fp16_op) : string :=
  let s := packed_fp16_fmt_suffix fmt in
  match op with
  | PackedAdd => ("add.rn." ++ s)%string
  | PackedSub => ("sub.rn." ++ s)%string
  | PackedMul => ("mul.rn." ++ s)%string
  | PackedFma => ("fma.rn." ++ s)%string
  | PackedMax => ("max." ++ s)%string
  | PackedMin => ("min." ++ s)%string
  | PackedTanhApprox => ("tanh.approx." ++ s)%string
  end.

(** ** 32-bit register packing and unpacking ([u32 <-> (lo16, hi16)]) *)

Definition packed_u16_mod : Z := 65536.
Definition packed_u32_mod : Z := 4294967296.

Definition packed_u16_valid (x : Z) : Prop := 0 <= x < packed_u16_mod.
Definition packed_u32_valid (w : Z) : Prop := 0 <= w < packed_u32_mod.

Definition pack_fp16x2 (lo hi : Z) : Z :=
  lo mod packed_u16_mod + packed_u16_mod * (hi mod packed_u16_mod).

Definition unpack_fp16_lo (w : Z) : Z := w mod packed_u16_mod.
Definition unpack_fp16_hi (w : Z) : Z := (w / packed_u16_mod) mod packed_u16_mod.

Definition unpack_fp16_lane (w : Z) (lane : nat) : Z :=
  if Nat.eqb lane 0 then unpack_fp16_lo w else unpack_fp16_hi w.

(** ** Target architecture capability guard ([sm_80] vs [sm_90a]) *)

Definition ptx_packed_fp16_arch_okb (arch : string) (fmt : packed_fp16_fmt) (op : packed_fp16_op) : bool :=
  if String.eqb arch "sm_90a"%string then true
  else if String.eqb arch "sm_80"%string then
    match fmt, op with
    | PackedF16, _ => true
    | PackedBF16, (PackedFma | PackedMax | PackedMin) => true
    | PackedBF16, (PackedAdd | PackedSub | PackedMul | PackedTanhApprox) => false
    end
  else false.

(** ** Conditional hardware conformance premises (zero axioms) *)

Record scalar_fp16_call : Type := mk_scalar_fp16_call {
  sf_fmt : packed_fp16_fmt; sf_op : packed_fp16_op; sf_a : Z; sf_b : Z; sf_c : Z
}.

Record packed_fp16_call : Type := mk_packed_fp16_call {
  pf_fmt : packed_fp16_fmt; pf_op : packed_fp16_op; pf_a : Z; pf_b : Z; pf_c : Z
}.

Definition scalar_fp16_device : Type := scalar_fp16_call -> Z -> Prop.
Definition packed_fp16_device : Type := packed_fp16_call -> Z -> Prop.

Definition packed_call_lane (call : packed_fp16_call) (lane : nat) : scalar_fp16_call :=
  mk_scalar_fp16_call (pf_fmt call) (pf_op call)
    (unpack_fp16_lane (pf_a call) lane)
    (unpack_fp16_lane (pf_b call) lane)
    (unpack_fp16_lane (pf_c call) lane).

(** Each packed SIMD lane executes its corresponding scalar [f16]/[bf16] operation
    independently, returning a valid 32-bit packed register word. *)
Definition packed_fp16_alu_conformance (arch : string)
    (scalar_dev : scalar_fp16_device) (packed_dev : packed_fp16_device) : Prop :=
  forall call out,
    ptx_packed_fp16_arch_okb arch (pf_fmt call) (pf_op call) = true ->
    packed_dev call out ->
    packed_u32_valid out /\
    scalar_dev (packed_call_lane call 0%nat) (unpack_fp16_lo out) /\
    scalar_dev (packed_call_lane call 1%nat) (unpack_fp16_hi out).

Definition a100_packed_fp16_alu_conformance
    (scalar_dev : scalar_fp16_device) (packed_dev : packed_fp16_device) : Prop :=
  packed_fp16_alu_conformance "sm_80"%string scalar_dev packed_dev.

Definition h100_packed_fp16_alu_conformance
    (scalar_dev : scalar_fp16_device) (packed_dev : packed_fp16_device) : Prop :=
  packed_fp16_alu_conformance "sm_90a"%string scalar_dev packed_dev.

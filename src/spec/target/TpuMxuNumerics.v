(** * Google TPU Systolic MXU Geometry and Conformance Premise.

    Minimal architectural specification of the TPU systolic Matrix Multiply Unit
    (128x128 on [TpuV5e], 256x256 on [TpuV6e]), zero-padded systolic dot
    product, and parameter-polymorphic conditional BF16->FP32 numerical
    conformance premise reusing [Kcert.Spec.target.MmaEnvelope].
    Pure definitions only; derived proofs live in
    [Kcert.Analyses.tpu.TpuTileAndXluTheory]. *)

From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.target Require Import TpuScratchpad MmaEnvelope MmaBFloatNumerics.
Import ListNotations.
Open Scope Z_scope.

Record tpu_mxu_geom : Type := {
  tmg_m : nat;
  tmg_n : nat;
  tmg_k : nat
}.

Definition tpu_mxu_geom_validb (g : tpu_gen) (geom : tpu_mxu_geom) : bool :=
  let d := Z.to_nat (tpu_mxu_dim g) in
  Nat.leb 1 (tmg_m geom) && Nat.leb (tmg_m geom) d &&
  Nat.leb 1 (tmg_n geom) && Nat.leb (tmg_n geom) d &&
  Nat.leb 1 (tmg_k geom) && Nat.leb (tmg_k geom) d.

(** Zero-pad lanes [k >= k_active] with [0] to prevent inactive-lane
    contamination in systolic MXU tiles. *)
Definition tpu_zero_pad (k_active : nat) (f : nat -> Z) (k : nat) : Z :=
  if Nat.ltb k k_active then f k else 0.

(** Exact reference dot product over [k < k_active]. *)
Definition tpu_exact_dot (k_active : nat) (a b : nat -> Z) : Z :=
  fold_right Z.add 0 (map (fun k => a k * b k) (seq 0 k_active)).

(** Exact zero-padded systolic dot product over full MXU dimension [dim],
    padding [k >= k_active] up to [dim] with [0]. *)
Definition tpu_padded_mxu_dot (dim k_active : nat) (a b : nat -> Z) : Z :=
  fold_right Z.add 0
    (map (fun k => tpu_zero_pad k_active a k * tpu_zero_pad k_active b k) (seq 0 dim)).

(** Construct the [mma_dot] scalar contraction input for one MXU output element. *)
Definition tpu_mxu_mma_dot (k_active : nat) (a b : nat -> Z) (acc : Z) : mma_dot :=
  {| mma_left := map a (seq 0 k_active);
     mma_right := map b (seq 0 k_active);
     mma_accumulator := acc |}.

(** IEEE-754 binary32 [+0.0] raw encoding for overwrite-mode MXU output. *)
Definition tpu_fp32_pos_zero : Z := 0.

(** Parametric conditional conformance premise for TPU BF16 -> FP32 MXU:
    - [native_overwrite]: seeds from [+0.0] and satisfies
      [mma_numerical_conformance bf16_mma_normal_spec params].
    - [native_accum]: accumulates into an FP32 VREG accumulator and satisfies
      [mma_numerical_conformance bf16_mma_normal_spec params]. *)
Definition tpu_mxu_bf16_conformance
    (params : mma_envelope_parameters)
    (native_overwrite : list Z -> list Z -> Z -> Prop)
    (native_accum : mma_dot -> Z -> Prop) : Prop :=
  mma_numerical_conformance bf16_mma_normal_spec params
    (fun d actual =>
      mma_accumulator d = tpu_fp32_pos_zero /\
      native_overwrite (mma_left d) (mma_right d) actual) /\
  mma_numerical_conformance bf16_mma_normal_spec params native_accum.

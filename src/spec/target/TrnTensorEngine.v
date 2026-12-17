(** * Trainium Tensor Engine Systolic Array Geometry and Conformance Premise.

    Minimal architectural specification of the NeuronCore systolic array
    ([128 x 128] stationary x [128 x 512] moving -> [128 x 512] rotated PSUM
    output) and the parameter-polymorphic conditional BF16->FP32 numerical
    conformance premise reusing [Kcert.Spec.target.MmaEnvelope].
    Pure definitions only; derived proofs live in
    [Kcert.Analyses.trainium.TrnLayoutAndPaddingTheory]. *)

From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.target Require Import MmaEnvelope MmaBFloatNumerics.
Import ListNotations.
Open Scope Z_scope.

Record trn_matmul_geom : Type := {
  tm_kp : nat;
  tm_mf : nat;
  tm_nf : nat
}.

Definition trn_matmul_geom_validb (g : trn_matmul_geom) : bool :=
  Nat.leb 1 (tm_kp g) && Nat.leb (tm_kp g) 128 &&
  Nat.leb 1 (tm_mf g) && Nat.leb (tm_mf g) 128 &&
  Nat.leb 1 (tm_nf g) && Nat.leb (tm_nf g) 512.

(** Stationary transpose: logical [A(m, k)] is loaded into stationary SBUF as
    [A_T(k, m)] with contraction axis [k] along the partition dimension. *)
Definition trn_stationary_transpose (a_logical : nat -> nat -> Z) (k m : nat) : Z :=
  a_logical m k.

(** Exact systolic dot product of stationary tile [A_T(k, m)] and moving tile
    [B(k, n)] producing rotated [PSUM] element [(m, n)]. *)
Definition trn_systolic_dot
    (kp : nat) (a_stat b_mov : nat -> nat -> Z) (m n : nat) : Z :=
  fold_right Z.add 0 (map (fun k => a_stat k m * b_mov k n) (seq 0 kp)).

(** Reference logical dot product [sum_{k < kp} A(m, k) * B(k, n)]. *)
Definition trn_logical_dot
    (kp : nat) (a_logical b_mov : nat -> nat -> Z) (m n : nat) : Z :=
  fold_right Z.add 0 (map (fun k => a_logical m k * b_mov k n) (seq 0 kp)).

(** Construct the [mma_dot] scalar contraction input for one rotated [(m, n)]
    output element of [nc_matmul]. *)
Definition trn_systolic_mma_dot
    (kp : nat) (a_stat b_mov : nat -> nat -> Z) (acc : Z) (m n : nat) : mma_dot :=
  {| mma_left := map (fun k => a_stat k m) (seq 0 kp);
     mma_right := map (fun k => b_mov k n) (seq 0 kp);
     mma_accumulator := acc |}.

(** IEEE-754 binary32 [+0.0] raw encoding used by [nc_matmul(accumulate=False)]. *)
Definition trn_fp32_pos_zero : Z := 0.

(** Parametric conditional conformance premise for Trainium
    BF16 -> FP32 [nc_matmul]:
    - [native_overwrite] ([accumulate=False]): seeds from [+0.0] and satisfies
      [mma_numerical_conformance bf16_mma_normal_spec params].
    - [native_accum] ([accumulate=True]): accumulates into a [PSUM]-resident
      FP32 accumulator and satisfies [mma_numerical_conformance]. *)
Definition trn_nc_matmul_bf16_conformance
    (params : mma_envelope_parameters)
    (native_overwrite : list Z -> list Z -> Z -> Prop)
    (native_accum : mma_dot -> Z -> Prop) : Prop :=
  mma_numerical_conformance bf16_mma_normal_spec params
    (fun d actual =>
      mma_accumulator d = trn_fp32_pos_zero /\
      native_overwrite (mma_left d) (mma_right d) actual) /\
  mma_numerical_conformance bf16_mma_normal_spec params native_accum.

(** * Trainium2 (NeuronCore-v3) Architectural Extensions Spec.

    Minimal architectural definitions for AWS Trainium2 (NeuronCore-v3 / [trn2]):
    - [LNC=2] dual-core SPMD configuration, disjoint outer-dimension slicing,
      and [nisa.core_barrier] collective synchronization across two NeuronCores.
    - OCP [float8_e4m3fn] [double_row] [nc_matmul] geometry ([K_p <= 256] split
      into at most two 128-deep systolic halves) and conditional conformance
      premise over [Kcert.Spec.target.MmaFp8Numerics].

    Pure definitions only; derived soundness results live in
    [Kcert.Analyses.trainium.Trn2ExtensionsTheory]. *)

From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.target Require Import MmaEnvelope MmaFp8Numerics TrnTensorEngine.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. LNC=2 Dual-Core SPMD Partitioning and Core Barrier *)

Record trn2_lnc_config : Type := {
  lnc_cores : Z;
  lnc_core_id : Z
}.

Definition trn2_lnc_config_validb (cfg : trn2_lnc_config) : bool :=
  ((lnc_cores cfg =? 1) || (lnc_cores cfg =? 2)) &&
  (0 <=? lnc_core_id cfg) &&
  (lnc_core_id cfg <? lnc_cores cfg).

(** Partition outer dimension [m] into disjoint per-core slices:
    - [LNC=1]: core [0] owns [[0, m)].
    - [LNC=2]: core [0] owns [[0, m/2)], core [1] owns [[m/2, m)]. *)
Definition trn2_lnc_slice_start (cfg : trn2_lnc_config) (m : Z) : Z :=
  if Z.eqb (lnc_cores cfg) 1 then 0
  else if Z.eqb (lnc_core_id cfg) 0 then 0
  else m / 2.

Definition trn2_lnc_slice_len (cfg : trn2_lnc_config) (m : Z) : Z :=
  if Z.eqb (lnc_cores cfg) 1 then m
  else if Z.eqb (lnc_core_id cfg) 0 then m / 2
  else m - m / 2.

(** Collective synchronization op ([nisa.core_barrier]) across the 2 logical
    NeuronCores of an [LNC=2] virtual core. *)
Record trn2_core_barrier_op : Type := {
  tcb_lnc_cores : Z;
  tcb_core_mask : list Z
}.

Definition trn2_core_barrier_validb (op : trn2_core_barrier_op) : bool :=
  Z.eqb (tcb_lnc_cores op) 2 &&
  existsb (Z.eqb 0) (tcb_core_mask op) &&
  existsb (Z.eqb 1) (tcb_core_mask op) &&
  forallb (fun c => (0 <=? c) && (c <? 2)) (tcb_core_mask op).

(** ** 2. OCP float8_e4m3fn double_row nc_matmul Geometry & Conformance *)

Inductive trn2_matmul_perf_mode : Type :=
| TrnPerfNone
| TrnPerfDoubleRow.

Record trn2_fp8_double_row_geom : Type := {
  tdr_kp : nat;
  tdr_mf : nat;
  tdr_nf : nat;
  tdr_perf_mode : trn2_matmul_perf_mode
}.

Definition trn2_fp8_double_row_geom_validb (g : trn2_fp8_double_row_geom) : bool :=
  match tdr_perf_mode g with
  | TrnPerfDoubleRow =>
      Nat.leb 1 (tdr_kp g) && Nat.leb (tdr_kp g) 256 &&
      Nat.leb 1 (tdr_mf g) && Nat.leb (tdr_mf g) 128 &&
      Nat.leb 1 (tdr_nf g) && Nat.leb (tdr_nf g) 512
  | TrnPerfNone => false
  end.

(** Split a [K_p <= 256] [double_row] contraction into at most two 128-deep
    systolic halves: lower half [0..lo) and upper half [lo..kp). *)
Definition trn2_double_row_lo_kp (kp : nat) : nat := Nat.min kp 128.
Definition trn2_double_row_hi_kp (kp : nat) : nat := (kp - Nat.min kp 128)%nat.

Definition trn2_double_row_split_dot
    (kp : nat) (a_stat b_mov : nat -> nat -> Z) (m n : nat) : Z :=
  let lo := trn2_double_row_lo_kp kp in
  let hi := trn2_double_row_hi_kp kp in
  trn_systolic_dot lo a_stat b_mov m n +
  trn_systolic_dot hi
    (fun k m' => a_stat (lo + k)%nat m')
    (fun k n' => b_mov (lo + k)%nat n') m n.

(** Polymorphic conditional conformance premise for Trainium2 OCP
    [float8_e4m3fn] -> FP32 [double_row] [nc_matmul] over [MmaFp8Numerics]:
    - [native_overwrite] ([accumulate=False]): seeds from [+0.0] and satisfies
      [fp8_mma_numerical_conformance e4m3_mma_spec params cap].
    - [native_accum] ([accumulate=True]): accumulates into a [PSUM]-resident
      FP32 accumulator and satisfies [fp8_mma_numerical_conformance]. *)
Definition trn2_nc_matmul_fp8_conformance
    (params cap : mma_envelope_parameters)
    (native_overwrite : list Z -> list Z -> Z -> Prop)
    (native_accum : mma_dot -> Z -> Prop) : Prop :=
  fp8_mma_numerical_conformance e4m3_mma_spec params cap
    (fun d actual =>
      mma_accumulator d = trn_fp32_pos_zero /\
      native_overwrite (mma_left d) (mma_right d) actual) /\
  fp8_mma_numerical_conformance e4m3_mma_spec params cap native_accum.

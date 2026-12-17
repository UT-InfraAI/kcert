(** * FP64 Scalar / [mma.sync.m8n8k4] DMMA & GH200 NVLink-C2C Coherent ATS Spec
    Minimal TCB target specification for:
    1. IEEE 754 binary64 ([f64]) scalar format descriptor and Ampere/Hopper
       [mma.sync.aligned.m8n8k4.row.col.f64.f64.f64.f64] exact warp fragment
       lane maps (1 [f64] A reg, 1 [f64] B reg, 2 [f64] D regs per lane) and
       conditional hardware conformance premises ([a100_dmma_f64_conformance],
       [h100_dmma_f64_conformance]).
    2. Grace-Hopper (GH200) NVLink-C2C coherent CPU-GPU memory ([ATS]) over
       [ScopedAcquireRelease.ScopeSys] ([gh200_nvlink_c2c_ats_conformance]).

    All derived bijectivity, DMMA conformance, and GH200 CPU<->GPU coherence
    proofs live in [Kcert.Analyses.staged.Fp64AndAtsTheory]. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory ScopedAcquireRelease.
Open Scope Z_scope.

(** ** 1. IEEE 754 binary64 ([f64]) scalar format & arithmetic interface *)

Definition f64_format_desc : floating_format_descriptor :=
  Build_floating_format_descriptor 11 52 1023 SpecialIEEE (Some 9221120237041090560).

Definition f64_raw_valid (raw : Z) : Prop := floating_raw_valid_desc f64_format_desc raw.

Record f64_scalar_ops := {
  f64_add : Z -> Z -> Z;
  f64_sub : Z -> Z -> Z;
  f64_mul : Z -> Z -> Z;
  f64_fma : Z -> Z -> Z -> Z;
}.

(** ** 2. Ampere/Hopper [mma.sync.aligned.m8n8k4.row.col.f64.f64.f64.f64] lane maps *)

Definition dmma_f64_a_lane (lane : Z) : Z * Z := (lane / 4, lane mod 4).
Definition dmma_f64_a_inv (row k : Z) : Z := 4 * row + k.

Definition dmma_f64_b_lane (lane : Z) : Z * Z := (lane mod 4, lane / 4).
Definition dmma_f64_b_inv (k col : Z) : Z := 4 * col + k.

Definition dmma_f64_d_lane (lane reg : Z) : Z * Z := (lane / 4, 2 * (lane mod 4) + reg).
Definition dmma_f64_d_inv (row col : Z) : Z * Z := (4 * row + col / 2, col mod 2).

Definition dmma_f64_load_a (A : Z -> Z -> Z) (lane : Z) : Z :=
  let '(r, k) := dmma_f64_a_lane lane in A r k.

Definition dmma_f64_load_b (B : Z -> Z -> Z) (lane : Z) : Z :=
  let '(k, c) := dmma_f64_b_lane lane in B k c.

Definition dmma_f64_load_c (C : Z -> Z -> Z) (lane reg : Z) : Z :=
  let '(r, c) := dmma_f64_d_lane lane reg in C r c.

Definition dmma_f64_dot4 (ops : f64_scalar_ops) (fragA fragB : Z -> Z)
    (row col c_val : Z) : Z :=
  let a0 := fragA (dmma_f64_a_inv row 0) in
  let b0 := fragB (dmma_f64_b_inv 0 col) in
  let a1 := fragA (dmma_f64_a_inv row 1) in
  let b1 := fragB (dmma_f64_b_inv 1 col) in
  let a2 := fragA (dmma_f64_a_inv row 2) in
  let b2 := fragB (dmma_f64_b_inv 2 col) in
  let a3 := fragA (dmma_f64_a_inv row 3) in
  let b3 := fragB (dmma_f64_b_inv 3 col) in
  f64_fma ops a3 b3
    (f64_fma ops a2 b2
      (f64_fma ops a1 b1
        (f64_fma ops a0 b0 c_val))).

Definition dmma_f64_step (ops : f64_scalar_ops)
    (fragA fragB : Z -> Z) (fragC : Z -> Z -> Z) (lane reg : Z) : Z :=
  let '(row, col) := dmma_f64_d_lane lane reg in
  dmma_f64_dot4 ops fragA fragB row col (fragC lane reg).

(** Conditional hardware conformance premises for [mma.sync.m8n8k4.f64] (zero axioms). *)
Definition dmma_f64_device := (Z -> Z) -> (Z -> Z) -> (Z -> Z -> Z) -> Z -> Z -> option Z.

Definition dmma_f64_conformance (ops : f64_scalar_ops) (dev : dmma_f64_device) : Prop :=
  forall fragA fragB fragC lane reg,
    (forall l, 0 <= l < 32 -> f64_raw_valid (fragA l) /\ f64_raw_valid (fragB l)) ->
    (forall l r, 0 <= l < 32 -> 0 <= r < 2 -> f64_raw_valid (fragC l r)) ->
    0 <= lane < 32 -> 0 <= reg < 2 ->
    dev fragA fragB fragC lane reg = Some (dmma_f64_step ops fragA fragB fragC lane reg).

Definition a100_dmma_f64_conformance (ops : f64_scalar_ops) (dev : dmma_f64_device) : Prop :=
  dmma_f64_conformance ops dev.

Definition h100_dmma_f64_conformance (ops : f64_scalar_ops) (dev : dmma_f64_device) : Prop :=
  dmma_f64_conformance ops dev.

(** ** 3. Grace-Hopper (GH200) NVLink-C2C Coherent CPU-GPU Memory ([ATS]) *)

Definition gh200_cpu_agent (tid : N) : scoped_thread :=
  {| st_gpu := 0%N; st_cluster := 0%N; st_cta := 0%N; st_tid := tid |}.

Definition gh200_gpu_agent (cluster cta tid : N) : scoped_thread :=
  {| st_gpu := 1%N; st_cluster := cluster; st_cta := cta; st_tid := tid |}.

Definition gh200_ats_unified_trace (trace : list scoped_event) : Prop :=
  Forall (fun e =>
    (st_gpu (se_thread e) = 0%N \/ st_gpu (se_thread e) = 1%N) /\
    se_domain e = GlobalDomain /\
    match se_op e with
    | OpReleaseStore sc | OpAcquireLoad sc | OpFenceAcqRel sc
    | OpRelaxedStore sc | OpRelaxedLoad sc => sc = ScopeSys
    | OpPlainLoad | OpPlainStore => True
    end) trace.

(** Conditional GH200 NVLink-C2C ATS conformance premise (zero axioms):
    unified CPU/GPU executions synchronizing via [ScopeSys] operations satisfy
    [ScopedAcquireRelease.scoped_causal_visibility]. *)
Definition gh200_nvlink_c2c_ats_conformance
    (device : byte_memory -> list scoped_event -> (nat -> nat -> Prop) -> Prop) : Prop :=
  forall initial trace rf,
    device initial trace rf ->
    gh200_ats_unified_trace trace ->
    exists sources, scoped_causal_visibility initial trace rf sources.

(** * Trainium Scratchpad (SBUF / PSUM) and Asymmetric Engine-Port Legality Spec.

    Minimal architectural definitions for AWS Trainium NeuronCore-v2 ([trn1])
    and NeuronCore-v3 ([trn2]) scratchpad geometry and engine-port legality.
    Pure definitions only; derived soundness proofs live in
    [Kcert.Analyses.trainium.TrnLifecycleTheory]. *)

From Stdlib Require Import ZArith.ZArith Bool.Bool.
Open Scope Z_scope.

Inductive trn_nc_gen : Type :=
| TrnNCv2
| TrnNCv3.

Inductive trn_engine : Type :=
| TrnDma
| TrnTensor
| TrnVector
| TrnScalar
| TrnGpSimd.

Inductive trn_mem_space : Type :=
| TrnHbm
| TrnSbuf
| TrnPsum.

Inductive trn_port_op : Type :=
| TrnOpDmaLoad
| TrnOpDmaStore
| TrnOpMatmul
| TrnOpTensorCopy
| TrnOpTensorTensor (src1 src2 dst : trn_mem_space)
| TrnOpTensorScalar (src dst : trn_mem_space)
| TrnOpTensorReduce (src dst : trn_mem_space)
| TrnOpActivation (src dst : trn_mem_space)
| TrnOpTranspose (bit_exact : bool)
| TrnOpMemset.

Record trn_sbuf_rect : Type := {
  sbuf_p_start : Z;
  sbuf_p_len : Z;
  sbuf_f_byte_start : Z;
  sbuf_f_byte_len : Z
}.

Definition trn_sbuf_partitions : Z := 128.
Definition trn_psum_banks : Z := 8.
Definition trn_psum_bank_fp32_elems : Z := 512.
Definition trn_psum_bank_bytes : Z := 2048.

Definition trn_psum_bank_validb (b : Z) : bool :=
  (0 <=? b) && (b <? trn_psum_banks).

Definition trn_sbuf_rect_validb (sbuf_part_bytes : Z) (r : trn_sbuf_rect) : bool :=
  (0 <=? sbuf_p_start r) &&
  (0 <? sbuf_p_len r) &&
  (sbuf_p_start r + sbuf_p_len r <=? trn_sbuf_partitions) &&
  (0 <=? sbuf_f_byte_start r) &&
  (0 <? sbuf_f_byte_len r) &&
  (sbuf_f_byte_start r + sbuf_f_byte_len r <=? sbuf_part_bytes).

Definition trn_mem_on_chipb (m : trn_mem_space) : bool :=
  match m with
  | TrnHbm => false
  | TrnSbuf | TrnPsum => true
  end.

Definition trn_mem_is_sbufb (m : trn_mem_space) : bool :=
  match m with
  | TrnSbuf => true
  | TrnHbm | TrnPsum => false
  end.

Definition trn_mem_is_psumb (m : trn_mem_space) : bool :=
  match m with
  | TrnPsum => true
  | TrnHbm | TrnSbuf => false
  end.

(** Asymmetric engine-port legality predicate.
    - [TrnDma]: [HBM <-> SBUF] loads and stores only.
    - [TrnTensor]: systolic [nc_matmul] ([SBUF -> PSUM]), and transpose only
      when not requiring bit-exact [NaN]/[Inf] preservation on [TrnNCv2]
      (NeuronCore-v2 Tensor Engine transpose corrupts special FP values).
    - [TrnGpSimd]: [SBUF <-> SBUF] only; never accesses [PSUM] or [HBM].
    - [TrnScalar]: on-chip activations ([SBUF]/[PSUM], never [HBM]), and
      [TrnOpTensorCopy] only on [TrnNCv3] (forbidden on [TrnNCv2]).
    - [TrnVector]: on-chip copy/scalar/reduce/transpose (bit-exact on both
      generations)/memset, and tensor-tensor ops forbidding simultaneous
      [PSUM] inputs and forbidding [HBM]. *)
Definition trn_port_legalb (gen : trn_nc_gen) (eng : trn_engine) (op : trn_port_op) : bool :=
  match eng, op with
  | TrnDma, TrnOpDmaLoad => true
  | TrnDma, TrnOpDmaStore => true
  | TrnDma, _ => false
  | TrnTensor, TrnOpMatmul => true
  | TrnTensor, TrnOpTranspose bit_exact =>
      negb bit_exact ||
      match gen with
      | TrnNCv3 => true
      | TrnNCv2 => false
      end
  | TrnTensor, _ => false
  | TrnGpSimd, TrnOpTensorTensor src1 src2 dst =>
      trn_mem_is_sbufb src1 && trn_mem_is_sbufb src2 && trn_mem_is_sbufb dst
  | TrnGpSimd, TrnOpTensorScalar src dst =>
      trn_mem_is_sbufb src && trn_mem_is_sbufb dst
  | TrnGpSimd, TrnOpTensorReduce src dst =>
      trn_mem_is_sbufb src && trn_mem_is_sbufb dst
  | TrnGpSimd, TrnOpActivation src dst =>
      trn_mem_is_sbufb src && trn_mem_is_sbufb dst
  | TrnGpSimd, _ => false
  | TrnScalar, TrnOpActivation src dst =>
      trn_mem_on_chipb src && trn_mem_on_chipb dst
  | TrnScalar, TrnOpTensorCopy =>
      match gen with
      | TrnNCv3 => true
      | TrnNCv2 => false
      end
  | TrnScalar, _ => false
  | TrnVector, TrnOpTensorCopy => true
  | TrnVector, TrnOpTensorScalar src dst =>
      trn_mem_on_chipb src && trn_mem_on_chipb dst
  | TrnVector, TrnOpTensorReduce src dst =>
      trn_mem_on_chipb src && trn_mem_on_chipb dst
  | TrnVector, TrnOpTranspose _ => true
  | TrnVector, TrnOpMemset => true
  | TrnVector, TrnOpTensorTensor src1 src2 dst =>
      trn_mem_on_chipb src1 && trn_mem_on_chipb src2 && trn_mem_on_chipb dst &&
      negb (trn_mem_is_psumb src1 && trn_mem_is_psumb src2)
  | TrnVector, _ => false
  end.

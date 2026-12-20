(** * Target Profile trn2 (NeuronCore-v3) Resource Limits.
    Architectural constants for AWS Trainium2 (NeuronCore-v3, LNC=2):
    - 128 SBUF partitions x 224 KiB per partition = 28 MiB total SBUF per core
    - 8 PSUM banks x 128 partitions x 512 FP32 elements (2 KiB) = 2 MiB PSUM
    - Up to 64 physical NeuronCore-v3 cores (32 LNC=2 logical cores) on trn2.48xlarge. *)

From Stdlib Require Import ZArith.ZArith.
From Kcert.Spec.target Require Import TrnScratchpad.
Open Scope Z_scope.

Definition trn2_sbuf_partitions : Z := 128.
Definition trn2_sbuf_partition_bytes : Z := 229376.   (* 224 KiB *)
Definition trn2_sbuf_total_bytes : Z := 29360128.     (* 28 MiB = 128 * 224 KiB *)
Definition trn2_psum_banks : Z := 8.
Definition trn2_psum_bytes : Z := 2097152.            (* 2 MiB = 8 * 128 * 2048 B *)
Definition trn2_max_cores : Z := 64.
Definition trn2_lnc : Z := 2.

Theorem trn2_limits_consistent :
  trn2_sbuf_partitions = trn_sbuf_partitions /\
  trn2_sbuf_total_bytes = trn2_sbuf_partitions * trn2_sbuf_partition_bytes /\
  trn2_psum_banks = trn_psum_banks /\
  trn2_psum_bytes = trn2_psum_banks * trn2_sbuf_partitions * trn_psum_bank_bytes /\
  0 < trn2_max_cores /\
  trn2_lnc = 2.
Proof. vm_compute; repeat split; discriminate || reflexivity. Qed.

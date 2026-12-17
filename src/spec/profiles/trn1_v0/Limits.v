(** * Target Profile trn1 (NeuronCore-v2) Resource Limits.
    Architectural constants for AWS Trainium1 (NeuronCore-v2, LNC=1):
    - 128 SBUF partitions x 192 KiB per partition = 24 MiB total SBUF per core
    - 8 PSUM banks x 128 partitions x 512 FP32 elements (2 KiB) = 2 MiB PSUM
    - Up to 32 NeuronCores per trn1.32xlarge host (LNC = 1). *)

From Stdlib Require Import ZArith.ZArith.
From Kcert.Spec.target Require Import TrnScratchpad.
Open Scope Z_scope.

Definition trn1_sbuf_partitions : Z := 128.
Definition trn1_sbuf_partition_bytes : Z := 196608.   (* 192 KiB *)
Definition trn1_sbuf_total_bytes : Z := 25165824.     (* 24 MiB = 128 * 192 KiB *)
Definition trn1_psum_banks : Z := 8.
Definition trn1_psum_bytes : Z := 2097152.            (* 2 MiB = 8 * 128 * 2048 B *)
Definition trn1_max_cores : Z := 32.
Definition trn1_lnc : Z := 1.

Theorem trn1_limits_consistent :
  trn1_sbuf_partitions = trn_sbuf_partitions /\
  trn1_sbuf_total_bytes = trn1_sbuf_partitions * trn1_sbuf_partition_bytes /\
  trn1_psum_banks = trn_psum_banks /\
  trn1_psum_bytes = trn1_psum_banks * trn1_sbuf_partitions * trn_psum_bank_bytes /\
  0 < trn1_max_cores /\
  trn1_lnc = 1.
Proof. vm_compute; repeat split; discriminate || reflexivity. Qed.

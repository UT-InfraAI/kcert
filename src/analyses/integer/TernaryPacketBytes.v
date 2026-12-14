(** The raw 128-bit load has the same byte window as sixteen scalar loads.
    This model retains scalar byte events and asserts no new atomicity. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory VectorTransport.
Import ListNotations.
Open Scope Z_scope.
Fixpoint ternary_read_chunks cells offset chunks := match chunks with
 | O=>Returned []
 | S rest=>bind_execution (read_bytes cells offset 4) (fun first=>
   bind_execution (ternary_read_chunks cells (offset+4) rest) (fun following=>Returned (first++following)))
 end.
Theorem ternary_read_chunks_exact : forall chunks cells offset,
 ternary_read_chunks cells offset chunks=read_bytes cells offset (4*chunks).
Proof.
 induction chunks as [|chunks IH];intros cells offset;[reflexivity|].
 cbn [ternary_read_chunks];rewrite IH.
 replace (4*S chunks)%nat with (4+4*chunks)%nat by lia.
 rewrite read_bytes_consecutive_expansion;reflexivity.
Qed.
Theorem ternary_packet_read_exact : forall cells offset,
 ternary_read_chunks cells offset 4=read_bytes cells offset 16.
Proof. intros;exact (ternary_read_chunks_exact 4 cells offset). Qed.

Definition ternary_guarded_read (aligned:bool) cells offset :=
 if aligned then ternary_read_chunks cells offset 4 else read_bytes cells offset 16.
Theorem ternary_guarded_read_exact : forall aligned cells offset,
 ternary_guarded_read aligned cells offset=read_bytes cells offset 16.
Proof. intros [] cells offset;[apply ternary_packet_read_exact|reflexivity]. Qed.

(** The fallback is a sequence of actual single-byte reads. Both lowering
    branches therefore have exactly the same complete result, including the
    first undefined/unsupported read; no successful-read premise is needed. *)
Fixpoint ternary_scalar_reads count cells offset := match count with
 | O=>Returned []
 | S rest=>bind_execution (read_bytes cells offset 1) (fun first=>
   bind_execution (ternary_scalar_reads rest cells (offset+1)) (fun following=>Returned (first++following))) end.
Theorem ternary_scalar_reads_exact : forall count cells offset,
 ternary_scalar_reads count cells offset=read_bytes cells offset count.
Proof.
 induction count as [|count IH];intros cells offset;[reflexivity|].
 cbn [ternary_scalar_reads];rewrite IH.
 replace (S count) with (1+count)%nat by lia.
 rewrite read_bytes_consecutive_expansion;reflexivity.
Qed.
Theorem ternary_wide_scalar_reads_exact : forall cells offset,
 ternary_read_chunks cells offset 4=ternary_scalar_reads 16 cells offset.
Proof. intros;rewrite ternary_packet_read_exact,ternary_scalar_reads_exact;reflexivity. Qed.

Definition ternary_wide_guard address index extent :=
 (0<=?index) && (16<=?extent) && (index<=?extent-16) && (Z.land address 15=?0).
Theorem ternary_wide_guard_safe : forall address index extent,
 ternary_wide_guard address index extent=true ->
 address mod 16=0 /\ forall lane,0<=lane<16 -> 0<=index+lane<extent.
Proof.
 intros address index extent Guard;unfold ternary_wide_guard in Guard.
 rewrite !Bool.andb_true_iff,!Z.leb_le,Z.eqb_eq in Guard.
 destruct Guard as [[[Lower Fits] Upper] Aligned].
 replace 15 with (Z.ones 4) in Aligned by reflexivity.
 rewrite Z.land_ones in Aligned by lia.
 split;[exact Aligned|intros lane Lane;lia].
Qed.

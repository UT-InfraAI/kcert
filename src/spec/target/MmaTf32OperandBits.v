(** * The TF32 operand-bits premise of the A100 [mma.sync] (approved by the user 2026-11-24)

    [mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32] takes its A and B operands in 32-bit registers.
    The premise states that the instruction reads only bits [31:13] of each operand register (the sign,
    the exponent and the ten TF32 fraction bits): a result the device may return for an input is also a
    result it may return for the input whose A and B words have their 13 low bits cleared
    ([Z.land w tf32_keep_mask]). The accumulator word is unchanged.

    The single-pass TF32 GEMM printer uses it to feed [w + 0x1000] instead of
    [(w + 0x1000) & 0xffffe000]: on a non-NaN word the two agree in bits [31:13]
    (analyses/split_tf32/Tf32MmaGemmOperandBits.v), so under the premise the instruction behaves as on the
    machine's [tf32_rna_word w].

    [native] is the instruction relation of one scalar output of the profile (as in
    [mma_tf32_numerical_conformance]); the premise is a parameter of the theorems that use it, never an axiom.
    The litmus is test/native/check_a100_mma_tf32_operand_bits.py. *)
From Stdlib Require Import ZArith.ZArith Lists.List.
From Kcert.Spec.target Require Import Tf32Numerics.
Import ListNotations.
Open Scope Z_scope.

(** The input with the 13 low bits of every A and B word cleared. *)
Definition mma_tf32_keep_word (w:Z) : Z := Z.land w tf32_keep_mask.
Definition mma_tf32_dot_keep (d:mma_tf32_dot) : mma_tf32_dot :=
  {|mma_tf32_left:=map mma_tf32_keep_word (mma_tf32_left d);
    mma_tf32_right:=map mma_tf32_keep_word (mma_tf32_right d);
    mma_tf32_accumulator:=mma_tf32_accumulator d|}.

(** ** The premise *)
Definition mma_tf32_operand_bits_conformance (native:mma_tf32_dot->Z->Prop) : Prop :=
  forall d v,native d v -> native (mma_tf32_dot_keep d) v.
(** The A100 instance: approved by the user on 2026-11-24, used only by the single-pass TF32 GEMM. *)
Definition a100_mma_tf32_operand_bits_conformance (native:mma_tf32_dot->Z->Prop) : Prop :=
  mma_tf32_operand_bits_conformance native.

(** ** Facts of the model *)
(** Clearing is idempotent: an input whose words are already TF32 words is its own cleared input. *)
Lemma mma_tf32_keep_word_idempotent : forall w,mma_tf32_keep_word (mma_tf32_keep_word w)=mma_tf32_keep_word w.
Proof. intros w;unfold mma_tf32_keep_word;rewrite <-Z.land_assoc,Z.land_diag;reflexivity. Qed.

(** Under the premise, a result of an input whose words agree in bits [31:13] with the words of [d'] is a
    result of [d'], when [d'] is already cleared. *)
Theorem mma_tf32_operand_bits_transfer : forall native,mma_tf32_operand_bits_conformance native ->
  forall d d' v,mma_tf32_dot_keep d=d' -> native d v -> native d' v.
Proof. intros native Bits d d' v <- Run;exact (Bits d v Run). Qed.

(** Compose Bonsai's source decode identities with the arbitrary-word dot. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Analyses.integer Require Import PackedTernaryDecode PackedTernaryDot PackedBonsaiDecode.
Import ListNotations.
Open Scope Z_scope.
Lemma bonsai_dp4a_terms : forall weight activation,
 fold_right Z.add 0 (dp4a_signed_terms activation weight)=bonsai_dot4 weight activation.
Proof.
 intros;unfold dp4a_signed_terms,bonsai_dot4,bonsai_domain.
 change (ternary_signed_byte activation 0*ternary_signed_byte weight 0+
  (ternary_signed_byte activation 8*ternary_signed_byte weight 8+
  (ternary_signed_byte activation 16*ternary_signed_byte weight 16+
  (ternary_signed_byte activation 24*ternary_signed_byte weight 24+0)))=
  ternary_signed_byte weight 0*ternary_signed_byte activation 0+
  (ternary_signed_byte weight 8*ternary_signed_byte activation 8+
  (ternary_signed_byte weight 16*ternary_signed_byte activation 16+
  (ternary_signed_byte weight 24*ternary_signed_byte activation 24+0))));ring.
Qed.
Theorem bonsai_q1_dp4a_exact : forall nibble activation accumulator,
 0<=nibble<16 -> dp4a_signed_word activation (bonsai_q1_decode nibble) accumulator=
 (accumulator+bonsai_scalar_dot4 bonsai_q1_weight nibble activation) mod 4294967296.
Proof.
 intros;unfold dp4a_signed_word;rewrite ternary_i32_fold_sum,bonsai_dp4a_terms,
 bonsai_q1_dot4_exact by assumption;reflexivity.
Qed.
Theorem bonsai_q2_dp4a_exact : forall byte activation accumulator,
 0<=byte<256 -> dp4a_signed_word activation (bonsai_q2_decode byte) accumulator=
 (accumulator+bonsai_scalar_dot4 bonsai_q2_weight byte activation) mod 4294967296.
Proof.
 intros;unfold dp4a_signed_word;rewrite ternary_i32_fold_sum,bonsai_dp4a_terms,
 bonsai_q2_dot4_exact by assumption;reflexivity.
Qed.
Theorem bonsai_q2_prmt_dp4a_exact : forall byte activation accumulator,
 0<=byte<256 -> dp4a_signed_word activation (bonsai_q2_prmt_decode byte) accumulator=
 (accumulator+bonsai_scalar_dot4 bonsai_q2_weight byte activation) mod 4294967296.
Proof.
 intros;unfold dp4a_signed_word;rewrite ternary_i32_fold_sum,bonsai_dp4a_terms,
 bonsai_q2_prmt_dot4_exact by assumption;reflexivity.
Qed.

(** Delay Q2 bias subtraction until the complete integer packet fold. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Analyses.integer Require Import PackedTernaryDecode PackedTernaryDot PackedBonsaiDecode BonsaiQ2Correction.
Import ListNotations.
Open Scope Z_scope.
Theorem q2_dp4a_deferred_step : forall byte activation weighted bias,
 0<=byte<256 ->
 (dp4a_signed_word activation (q2_unsigned_codes byte) weighted-
  dp4a_signed_word activation 16843009 bias) mod 4294967296=
 dp4a_signed_word activation (bonsai_q2_decode byte) ((weighted-bias) mod 4294967296).
Proof.
 intros byte activation weighted bias Byte;unfold dp4a_signed_word.
 rewrite !ternary_i32_fold_sum,<-Zminus_mod by lia.
 replace (weighted+fold_right Z.add 0 (dp4a_signed_terms activation (q2_unsigned_codes byte))-
   (bias+fold_right Z.add 0 (dp4a_signed_terms activation 16843009))) with
  ((weighted-bias)+(fold_right Z.add 0 (dp4a_signed_terms activation (q2_unsigned_codes byte))-
    fold_right Z.add 0 (dp4a_signed_terms activation 16843009))) by ring.
 rewrite q2_bias_terms by assumption.
 rewrite (Z.add_mod ((weighted-bias) mod 4294967296)
   (fold_right Z.add 0 (dp4a_signed_terms activation (bonsai_q2_decode byte))) 4294967296) by lia.
 rewrite Z.mod_mod by lia.
 rewrite <-(Z.add_mod (weighted-bias)
   (fold_right Z.add 0 (dp4a_signed_terms activation (bonsai_q2_decode byte))) 4294967296) by lia.
 reflexivity.
Qed.
Fixpoint q2_deferred_fold (packets:list (Z*Z)) weighted bias :=
 match packets with
 | []=>(weighted-bias) mod 4294967296
 | (byte,activation)::rest=>q2_deferred_fold rest
   (dp4a_signed_word activation (q2_unsigned_codes byte) weighted)
   (dp4a_signed_word activation 16843009 bias)
 end.
Fixpoint q2_decoded_fold (packets:list (Z*Z)) accumulator :=
 match packets with
 | []=>accumulator
 | (byte,activation)::rest=>q2_decoded_fold rest
   (dp4a_signed_word activation (bonsai_q2_decode byte) accumulator)
 end.
Theorem q2_deferred_fold_correct : forall packets weighted bias,
 Forall (fun packet=>0<=fst packet<256) packets ->
 q2_deferred_fold packets weighted bias=
 q2_decoded_fold packets ((weighted-bias) mod 4294967296).
Proof.
 induction packets as [|[byte activation] rest IH];intros weighted bias Valid;[reflexivity|].
 inversion Valid as [|first following Byte Rest];subst.
 cbn [q2_deferred_fold q2_decoded_fold].
 rewrite IH by exact Rest.
 rewrite q2_dp4a_deferred_step by exact Byte.
 reflexivity.
Qed.


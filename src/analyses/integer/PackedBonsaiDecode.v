(** Bonsai's contiguous Q1/Q2 codes decoded to four signed bytes.
    Finite checks establish the exact word identities, not a native instruction
    correspondence or a registered compiler transformation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Analyses.integer Require Import PackedTernaryDecode.
Import ListNotations.
Open Scope Z_scope.

Definition bonsai_q1_decode nibble :=
  let spread := Z.land (nibble * 2113665) 16843009 in
  Z.land (Z.lor (Z.lnot (spread * 255)) spread) 4294967295.
Definition bonsai_q2_decode byte :=
  let pairs := Z.land (Z.lor byte (Z.shiftl byte 12)) 983055 in
  let spread := Z.land (Z.lor pairs (Z.shiftl pairs 6)) 50529027 in
  Z.lxor ((Z.lor spread 2155905152 - 16843009) mod 4294967296) 2155905152.
Definition bonsai_q1_weight nibble lane := 2 * (Z.shiftr nibble lane mod 2) - 1.
Definition bonsai_q2_weight byte lane := Z.shiftr byte (2*lane) mod 4 - 1.
Definition bonsai_domain bound := map Z.of_nat (seq 0 bound).
Definition bonsai_decode_check bound decode weight :=
 forallb (fun packed => forallb (fun lane =>
   ternary_signed_byte (decode packed) (8*lane) =? weight packed lane)
   (bonsai_domain 4)) (bonsai_domain bound).
Lemma bonsai_q1_decode_checked : bonsai_decode_check 16 bonsai_q1_decode bonsai_q1_weight = true.
Proof. vm_compute; reflexivity. Qed.
Lemma bonsai_q2_decode_checked : bonsai_decode_check 256 bonsai_q2_decode bonsai_q2_weight = true.
Proof. vm_compute; reflexivity. Qed.
Lemma bonsai_domain_complete : forall bound value,
 0 <= value < Z.of_nat bound -> In value (bonsai_domain bound).
Proof.
 intros bound value Bound; unfold bonsai_domain; apply in_map_iff.
 exists (Z.to_nat value); split.
 - rewrite Z2Nat.id by lia; reflexivity.
 - apply in_seq; lia.
Qed.
Lemma bonsai_checked_decode_sound : forall bound decode weight,
 bonsai_decode_check bound decode weight = true ->
 forall packed lane, 0 <= packed < Z.of_nat bound -> 0 <= lane < 4 ->
 ternary_signed_byte (decode packed) (8*lane) = weight packed lane.
Proof.
 intros bound decode weight Checked packed lane Packed Lane.
 unfold bonsai_decode_check in Checked.
 apply forallb_forall with (x:=packed) in Checked; [|apply bonsai_domain_complete; exact Packed].
 apply forallb_forall with (x:=lane) in Checked; [|apply bonsai_domain_complete; exact Lane].
 apply Z.eqb_eq; exact Checked.
Qed.
Theorem bonsai_q1_decode_signed_byte : forall nibble lane,
 0 <= nibble < 16 -> 0 <= lane < 4 ->
 ternary_signed_byte (bonsai_q1_decode nibble) (8*lane) = bonsai_q1_weight nibble lane.
Proof. apply (bonsai_checked_decode_sound 16 _ _ bonsai_q1_decode_checked). Qed.
Theorem bonsai_q2_decode_signed_byte : forall byte lane,
 0 <= byte < 256 -> 0 <= lane < 4 ->
 ternary_signed_byte (bonsai_q2_decode byte) (8*lane) = bonsai_q2_weight byte lane.
Proof. apply (bonsai_checked_decode_sound 256 _ _ bonsai_q2_decode_checked). Qed.

Definition bonsai_dot4 word activations :=
 fold_right Z.add 0 (map (fun lane =>
   ternary_signed_byte word (8*lane) * ternary_signed_byte activations (8*lane))
   (bonsai_domain 4)).
Definition bonsai_scalar_dot4 (weight : Z -> Z -> Z) packed activations :=
 fold_right Z.add 0 (map (fun lane =>
   weight packed lane * ternary_signed_byte activations (8*lane)) (bonsai_domain 4)).
Lemma bonsai_dot4_decode : forall bound decode weight,
 bonsai_decode_check bound decode weight = true ->
 forall packed activations, 0 <= packed < Z.of_nat bound ->
 bonsai_dot4 (decode packed) activations = bonsai_scalar_dot4 weight packed activations.
Proof.
 intros bound decode weight Checked packed activations Packed.
 unfold bonsai_dot4, bonsai_scalar_dot4; f_equal; apply map_ext_in.
 intros lane Member; rewrite (bonsai_checked_decode_sound bound decode weight Checked packed lane Packed).
 - reflexivity.
 - unfold bonsai_domain in Member; apply in_map_iff in Member.
   destruct Member as [n [E Member]]; apply in_seq in Member; lia.
Qed.
Theorem bonsai_q1_dot4_exact : forall nibble activations,
 0 <= nibble < 16 -> bonsai_dot4 (bonsai_q1_decode nibble) activations =
 bonsai_scalar_dot4 bonsai_q1_weight nibble activations.
Proof. apply (bonsai_dot4_decode 16 _ _ bonsai_q1_decode_checked). Qed.
Theorem bonsai_q2_dot4_exact : forall byte activations,
 0 <= byte < 256 -> bonsai_dot4 (bonsai_q2_decode byte) activations =
 bonsai_scalar_dot4 bonsai_q2_weight byte activations.
Proof. apply (bonsai_dot4_decode 256 _ _ bonsai_q2_decode_checked). Qed.
Theorem bonsai_q1_product_headroom : forall activation code,
 -128 <= activation <= 127 -> 0 <= code <= 1 -> -128 <= activation*(2*code-1) <= 128.
Proof. intros; nia. Qed.
Theorem bonsai_q2_product_headroom : forall activation code,
 -128 <= activation <= 127 -> 0 <= code < 4 -> -256 <= activation*(code-1) <= 256.
Proof. intros; nia. Qed.
Theorem bonsai_q8_subblock_headroom : forall sum,
 -8192 <= sum <= 8192 -> -(2^31) <= sum < 2^31.
Proof. intros; lia. Qed.

(** Every selector is in 0..3, so PTX prmt's sign-replicating selector
    bit is clear. The other input word is unused. *)
Definition bonsai_q2_prmt_selectors byte :=
 let pairs := Z.land (Z.lor byte (Z.shiftl byte 4)) 3855 in
 Z.land (Z.lor pairs (Z.shiftl pairs 2)) 13107.
Definition bonsai_q2_prmt_decode byte :=
 let selectors := bonsai_q2_prmt_selectors byte in
 fold_right Z.add 0 (map (fun lane =>
   Z.shiftl (Z.shiftr 33620223 (8 * (Z.shiftr selectors (4*lane) mod 16)) mod 256) (8*lane))
   (bonsai_domain 4)).
Lemma bonsai_q2_prmt_checked : bonsai_decode_check 256 bonsai_q2_prmt_decode bonsai_q2_weight = true.
Proof. vm_compute; reflexivity. Qed.
Theorem bonsai_q2_prmt_signed_byte : forall byte lane,
 0 <= byte < 256 -> 0 <= lane < 4 ->
 ternary_signed_byte (bonsai_q2_prmt_decode byte) (8*lane) = bonsai_q2_weight byte lane.
Proof. apply (bonsai_checked_decode_sound 256 _ _ bonsai_q2_prmt_checked). Qed.
Theorem bonsai_q2_prmt_dot4_exact : forall byte activations,
 0 <= byte < 256 -> bonsai_dot4 (bonsai_q2_prmt_decode byte) activations =
 bonsai_scalar_dot4 bonsai_q2_weight byte activations.
Proof. apply (bonsai_dot4_decode 256 _ _ bonsai_q2_prmt_checked). Qed.

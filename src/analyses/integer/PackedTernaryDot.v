(** PTX signed-byte dot arithmetic and the scalar i8/i32 expansion agree.
    dp4a forms four signed byte products and accumulates modulo 2^32.
    Hardware/compiler correspondence remains the versioned native premise. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar.
From Kcert.Analyses.integer Require Import PackedTernaryDecode PackedTernaryWord.
Import ListNotations.
Open Scope Z_scope.

Definition dp4a_signed_terms activation weight :=
 map (fun shift=>ternary_signed_byte activation shift*ternary_signed_byte weight shift) [0;8;16;24].
Definition dp4a_signed_word activation weight accumulator :=
 ternary_i32_fold (dp4a_signed_terms activation weight) accumulator.
Definition ternary_scalar_group activation word shift :=
 map (fun lane=>ternary_signed_byte activation (8*lane)*(Z.shiftr word (shift+8*lane) mod 4-2)) [0;1;2;3].

Theorem dp4a_ternary_word_matches_four_products : forall activation word shift accumulator,
 dp4a_signed_word activation (ternary_native_decode (ternary_mask_word word shift)) accumulator=
 ternary_i32_fold (ternary_scalar_group activation word shift) accumulator.
Proof.
 intros activation word shift accumulator.
 destruct (ternary_native_word_four_bytes word shift) as [B0 [B1 [B2 B3]]].
 unfold dp4a_signed_word,dp4a_signed_terms,ternary_scalar_group.
 change (ternary_i32_fold
  [ternary_signed_byte activation 0*ternary_signed_byte (ternary_native_decode (ternary_mask_word word shift)) 0;
   ternary_signed_byte activation 8*ternary_signed_byte (ternary_native_decode (ternary_mask_word word shift)) 8;
   ternary_signed_byte activation 16*ternary_signed_byte (ternary_native_decode (ternary_mask_word word shift)) 16;
   ternary_signed_byte activation 24*ternary_signed_byte (ternary_native_decode (ternary_mask_word word shift)) 24] accumulator=
  ternary_i32_fold
  [ternary_signed_byte activation 0*(Z.shiftr word (shift+0) mod 4-2);
   ternary_signed_byte activation 8*(Z.shiftr word (shift+8) mod 4-2);
   ternary_signed_byte activation 16*(Z.shiftr word (shift+16) mod 4-2);
   ternary_signed_byte activation 24*(Z.shiftr word (shift+24) mod 4-2)] accumulator).
 rewrite B0,B1,B2,B3,Z.add_0_r;reflexivity.
Qed.

Definition ternary_source_byte_product byte code :=
 normalize_bits Index64 (Integer W32)
  (normalize_bits Index64 (Integer W32) (signed_bits Index64 (Integer W8) byte)*
   normalize_bits Index64 (Integer W32) (code-2)).
Definition ternary_source_byte_product_check :=
 forallb (fun byte=>forallb (fun code=>
  ternary_source_byte_product (Z.of_nat byte) code =?
  normalize_bits Index64 (Integer W32) (signed_bits Index64 (Integer W8) (Z.of_nat byte)*(code-2)))
  ternary_code_domain) (seq 0 256).
Lemma ternary_source_byte_products_checked : ternary_source_byte_product_check=true.
Proof. vm_compute;reflexivity. Qed.
Theorem ternary_source_byte_product_exact : forall byte code,
 0<=byte<256 -> 0<=code<4 ->
 ternary_source_byte_product byte code=
 normalize_bits Index64 (Integer W32) (signed_bits Index64 (Integer W8) byte*(code-2)).
Proof.
 intros byte code Byte Code;pose proof ternary_source_byte_products_checked as Checked.
 unfold ternary_source_byte_product_check in Checked.
 apply forallb_forall with (x:=Z.to_nat byte) in Checked;[|apply in_seq;lia].
 apply forallb_forall with (x:=code) in Checked;[|apply ternary_code_domain_complete;exact Code].
 rewrite Z2Nat.id in Checked by lia;apply Z.eqb_eq;exact Checked.
Qed.

Theorem ternary_i32_fold_normalized_terms : forall terms initial,
 ternary_i32_fold (map (fun value=>value mod 4294967296) terms) initial=ternary_i32_fold terms initial.
Proof.
 induction terms as [|head rest IH];intros initial;cbn;[reflexivity|].
 rewrite IH;f_equal;unfold ternary_i32_add;apply Z.add_mod_idemp_r;lia.
Qed.

Theorem dp4a_signed_accumulator_bits : forall activation weight accumulator,
 dp4a_signed_word activation weight (signed_bits Index64 (Integer W32) accumulator)=
 dp4a_signed_word activation weight accumulator.
Proof.
 intros;unfold dp4a_signed_word;rewrite !ternary_i32_fold_sum.
 rewrite Z.add_mod by lia.
 change ((normalize_bits Index64 (Integer W32) (signed_bits Index64 (Integer W32) accumulator)+
   fold_right Z.add 0 (dp4a_signed_terms activation weight) mod 4294967296) mod 4294967296=
   (accumulator+fold_right Z.add 0 (dp4a_signed_terms activation weight)) mod 4294967296).
 rewrite signed_bits_same_bits;unfold normalize_bits.
 rewrite <-Z.add_mod by lia;reflexivity.
Qed.

Lemma ternary_i32_fold_append : forall first second initial,
 ternary_i32_fold (first++second) initial=ternary_i32_fold second (ternary_i32_fold first initial).
Proof.
 induction first as [|head rest IH];intros second initial;cbn.
 - rewrite !ternary_i32_fold_sum;rewrite Z.add_mod_idemp_l by lia;reflexivity.
 - apply IH.
Qed.
Fixpoint native_ternary_dot_packets packets word accumulator := match packets with
 | []=>accumulator mod 4294967296
 | (activation,shift)::following=>native_ternary_dot_packets following word
   (dp4a_signed_word activation (ternary_native_decode (ternary_mask_word word shift)) accumulator)
 end.
Definition scalar_ternary_dot_terms packets word :=
 flat_map (fun packet=>ternary_scalar_group (fst packet) word (snd packet)) packets.
Theorem native_ternary_dot_packets_exact : forall packets word accumulator,
 native_ternary_dot_packets packets word accumulator=
 ternary_i32_fold (scalar_ternary_dot_terms packets word) accumulator.
Proof.
 induction packets as [|[activation shift] rest IH];intros word accumulator;[reflexivity|].
 cbn [native_ternary_dot_packets];rewrite dp4a_ternary_word_matches_four_products,IH.
 unfold scalar_ternary_dot_terms at 2;cbn [flat_map fst snd].
 rewrite ternary_i32_fold_append;reflexivity.
Qed.

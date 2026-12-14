(** * Exact raw floating literals in the MLIR hexadecimal syntax.
    Printing changes no value or floating operation. The external MLIR parser
    must interpret these hexadecimal digits as the declared format's bits. *)
From Stdlib Require Import Strings.String Strings.Ascii ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingValue.
Open Scope string_scope.
Open Scope Z_scope.

Definition floating_hex_digit digit : ascii :=
  Ascii.ascii_of_nat (Z.to_nat (if digit <? 10 then 48 + digit else 55 + digit)).
Fixpoint floating_hex_digits (count:nat) (raw:Z) : string := match count with
  | O=>EmptyString
  | S remaining=>floating_hex_digits remaining (raw / 16) ++
      String (floating_hex_digit (raw mod 16)) EmptyString end.
Definition floating_hex_digit_value character : Z :=
  let code:=Z.of_nat (Ascii.nat_of_ascii character) in
  if code <? 58 then code-48 else code-55.
Lemma floating_string_length_append : forall left right,
  String.length (left ++ right)=(String.length left+String.length right)%nat.
Proof. induction left;intros right;cbn;[reflexivity|rewrite IHleft;reflexivity]. Qed.
Fixpoint floating_hex_value text : Z := match text with
  | EmptyString=>0
  | String digit rest=>floating_hex_digit_value digit *
      16 ^ Z.of_nat (String.length rest) + floating_hex_value rest end.

Lemma floating_hex_digit_roundtrip : forall digit,
  0<=digit<16 -> floating_hex_digit_value (floating_hex_digit digit)=digit.
Proof.
  intros digit H.
  assert (E:digit=0 \/ digit=1 \/ digit=2 \/ digit=3 \/ digit=4 \/ digit=5 \/
    digit=6 \/ digit=7 \/ digit=8 \/ digit=9 \/ digit=10 \/ digit=11 \/
    digit=12 \/ digit=13 \/ digit=14 \/ digit=15) by lia.
  repeat destruct E as [E|E];subst digit;vm_compute;reflexivity.
Qed.
Lemma floating_hex_value_snoc : forall text digit,
  floating_hex_value (text ++ String digit EmptyString)=
  16 * floating_hex_value text + floating_hex_digit_value digit.
Proof.
  induction text as [|head rest IH];intros digit.
  - change (floating_hex_digit_value digit*1+0=16*0+floating_hex_digit_value digit);ring.
  - change (floating_hex_digit_value head * 16 ^ Z.of_nat (String.length (rest ++ String digit EmptyString)) +
      floating_hex_value (rest ++ String digit EmptyString) =
      16 * (floating_hex_digit_value head * 16 ^ Z.of_nat (String.length rest) + floating_hex_value rest) + floating_hex_digit_value digit).
  rewrite floating_string_length_append,IH;cbn [String.length].
  replace (Z.of_nat (String.length rest + 1)) with (Z.of_nat (String.length rest)+1) by lia.
  rewrite Z.pow_add_r by lia;rewrite Z.pow_1_r;ring.
Qed.
Theorem floating_hex_digits_roundtrip : forall count raw,
  0<=raw<16 ^ Z.of_nat count -> floating_hex_value (floating_hex_digits count raw)=raw.
Proof.
  induction count as [|count IH];intros raw H.
  - cbn in H|-*;lia.
  - cbn [floating_hex_digits];rewrite floating_hex_value_snoc.
    rewrite floating_hex_digit_roundtrip by (apply Z.mod_pos_bound;lia).
    rewrite IH.
    + pose proof (Z.div_mod raw 16 ltac:(lia));lia.
    + split;[apply Z.div_pos;lia|].
      apply Z.div_lt_upper_bound;[lia|].
      replace (Z.of_nat (S count)) with (Z.of_nat count+1) in H by lia.
      rewrite Z.pow_add_r in H by lia;cbn in H;nia.
Qed.
Definition floating_literal_text format raw : option string :=
  if floating_raw_validb format raw then
    Some ("0x" ++ floating_hex_digits ((2 * floating_bytes format)%nat) raw)
  else None.

Theorem floating_literal_text_valid : forall format raw text,
  floating_literal_text format raw=Some text -> floating_raw_valid format raw.
Proof.
  intros format raw text H;unfold floating_literal_text in H.
  destruct (floating_raw_validb format raw) eqn:E;[apply floating_raw_validb_spec;exact E|discriminate].
Qed.
Lemma floating_hex_digits_length : forall count raw,
  String.length (floating_hex_digits count raw)=count.
Proof.
  induction count as [|count IH];intros raw;cbn;[reflexivity|].
  rewrite floating_string_length_append,IH;cbn;lia.
Qed.
Theorem floating_literal_text_width : forall format raw text,
  floating_literal_text format raw=Some text ->
  String.length text=(2 + 2 * floating_bytes format)%nat.
Proof.
  intros format raw text H;unfold floating_literal_text in H.
  destruct (floating_raw_validb format raw);[|discriminate].
  inversion H;subst;cbn;rewrite floating_hex_digits_length;destruct format;reflexivity.
Qed.
Theorem floating_literal_text_bits : forall format raw text,
  floating_literal_text format raw=Some text ->
  exists digits,text="0x" ++ digits /\ floating_hex_value digits=raw.
Proof.
  intros format raw text H;unfold floating_literal_text in H.
  destruct (floating_raw_validb format raw) eqn:E;[|discriminate].
  apply floating_raw_validb_spec in E.
  inversion H;subst text;eexists;split;[reflexivity|].
  apply floating_hex_digits_roundtrip;destruct format;exact E.
Qed.

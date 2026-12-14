(** Literal Bonsai codebooks retain the complete packed decode word. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Analyses.integer Require Import PackedBonsaiDecode.
From Kcert.Analyses.lookup Require Import ConstantTable.
Import ListNotations.
Open Scope Z_scope.
Definition bonsai_q1_lookup_words : list Z := [4294967295;4294967041;4294902271;4294902017;4278321151;4278320897;4278256127;4278255873;33554431;33554177;33489407;33489153;16908287;16908033;16843263;16843009].
Definition bonsai_q2_lookup_words : list Z := [65535;65280;65281;65282;255;0;1;2;511;256;257;258;767;512;513;514].
Definition bonsai_q1_lookup_decode nibble:=constant_table_source bonsai_q1_lookup_words nibble.
Definition bonsai_q2_lookup_decode byte:=Z.lor
 (constant_table_source bonsai_q2_lookup_words (byte mod 16))
 (Z.shiftl (constant_table_source bonsai_q2_lookup_words (Z.shiftr byte 4)) 16).
Definition bonsai_q1_lookup_check:=forallb (fun code=>
 Z.eqb (bonsai_q1_lookup_decode code) (bonsai_q1_decode code)) (bonsai_domain 16).
Lemma bonsai_q1_lookup_checked:bonsai_q1_lookup_check=true.
Proof. vm_compute;reflexivity. Qed.
Theorem bonsai_q1_lookup_exact : forall code,
 0<=code<16 -> bonsai_q1_lookup_decode code=bonsai_q1_decode code.
Proof.
 intros code Bound;pose proof bonsai_q1_lookup_checked as Checked.
 unfold bonsai_q1_lookup_check in Checked.
 apply forallb_forall with (x:=code) in Checked;[apply Z.eqb_eq;exact Checked|].
 apply bonsai_domain_complete;exact Bound.
Qed.
Definition bonsai_q2_lookup_check:=forallb (fun code=>
 Z.eqb (bonsai_q2_lookup_decode code) (bonsai_q2_decode code)) (bonsai_domain 256).
Lemma bonsai_q2_lookup_checked:bonsai_q2_lookup_check=true.
Proof. vm_compute;reflexivity. Qed.
Theorem bonsai_q2_lookup_exact : forall code,
 0<=code<256 -> bonsai_q2_lookup_decode code=bonsai_q2_decode code.
Proof.
 intros code Bound;pose proof bonsai_q2_lookup_checked as Checked.
 unfold bonsai_q2_lookup_check in Checked.
 apply forallb_forall with (x:=code) in Checked;[apply Z.eqb_eq;exact Checked|].
 apply bonsai_domain_complete;exact Bound.
Qed.

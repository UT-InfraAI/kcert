(** Closed arithmetic facts for four-slot phase staging. These concern integer ownership,
    border predicates and low address bits; they add no floating or device hypothesis. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat Lia.

Lemma phase_staging_copy4_ownership : forall blocks n,
 (n<32*blocks)%nat ->
 let owner:=((n/4) mod 8)%nat in let group:=((n/4)/8)%nat in let word:=(n mod 4)%nat in
 (owner<8 /\ group<blocks /\ word<4 /\ n=32*group+4*owner+word)%nat.
Proof.
 intros blocks n Bound;cbn zeta.
 pose proof (Nat.div_mod n 4 ltac:(lia)) as N.
 pose proof (Nat.div_mod (n/4) 8 ltac:(lia)) as Q.
 pose proof (Nat.mod_upper_bound n 4 ltac:(lia)) as K.
 pose proof (Nat.mod_upper_bound (n/4) 8 ltac:(lia)) as O.
 repeat split;nia.
Qed.
Lemma phase_staging_copy4_unique : forall group owner word group' owner' word',
 (owner<8)%nat -> (owner'<8)%nat -> (word<4)%nat -> (word'<4)%nat ->
 (32*group+4*owner+word=32*group'+4*owner'+word')%nat ->
 group=group' /\ owner=owner' /\ word=word'.
Proof. intros;assert (group=group') by lia;assert (owner=owner') by lia;repeat split;lia. Qed.
Lemma phase_staging_copy4_inside : forall start width word,
 (0<=start)%Z -> (start+3<width)%Z -> (0<=word<=3)%Z ->
 (0<=start+word<width)%Z.
Proof. intros;lia. Qed.
Lemma phase_staging_small_sum_exact : forall first second,
 (0<=first<1073741824)%Z -> (0<=second<1073741824)%Z ->
 ((first+second) mod 4294967296=first+second)%Z.
Proof. intros;apply Z.mod_small;lia. Qed.
Lemma phase_staging_unsigned_border : forall modulus value width,
 (2147483648<=modulus)%Z -> (-1073741824<=value<1073741824)%Z ->
 (0<=width<1073741824)%Z ->
 ((value mod modulus<width)%Z <-> (0<=value<width)%Z).
Proof.
 intros modulus value width Modulus Value Width.
 destruct (Z_le_dec 0 value) as [Positive|Negative].
 - rewrite Z.mod_small by lia;lia.
 - assert (Shift:(value mod modulus=(value+modulus) mod modulus)%Z).
   { replace value with ((value+modulus)+(-1)*modulus)%Z at 1 by ring.
     rewrite Z.mod_add by lia;reflexivity. }
   rewrite Shift,Z.mod_small by lia;lia.
Qed.
Lemma phase_staging_pointer_low_alignment : forall pointer source,
 (((pointer mod 4294967296)+4*source) mod 16=(pointer+4*source) mod 16)%Z.
Proof.
 intros pointer source.
 pose proof (Z.div_mod pointer 4294967296 ltac:(lia)) as Parts.
 replace (pointer+4*source)%Z with
  (((pointer mod 4294967296)+4*source)+((pointer/4294967296)*268435456)*16)%Z by lia.
 rewrite Z.mod_add by lia;reflexivity.
Qed.
Lemma phase_staging_copy4_row_containment : forall columns group word,
 (0<columns)%nat -> (word<4)%nat ->
 ((4*group+word)/(4*columns)=group/columns)%nat.
Proof.
 intros columns group word Positive Word;symmetry.
 apply Nat.div_unique with (r:=(4*(group mod columns)+word)%nat).
 - pose proof (Nat.mod_upper_bound group columns ltac:(lia));nia.
 - pose proof (Nat.div_mod group columns ltac:(lia));nia.
Qed.
Lemma phase_staging_shared_copy_alignment : forall base offset,
 (base mod 16=0)%Z -> ((base+4*(4*offset)) mod 16=0)%Z.
Proof.
 intros;replace (base+4*(4*offset))%Z with (base+offset*16)%Z by ring.
 rewrite Z.mod_add by lia;exact H.
Qed.

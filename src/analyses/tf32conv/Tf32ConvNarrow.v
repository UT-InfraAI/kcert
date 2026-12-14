(** Closed integer facts for the 32-bit index TF32 direct convolution (#544, [tg_narrow_selectedb] in
    emit/Tf32ConvPrinter.v). With headroom below 2^30, 32-bit two's-complement index arithmetic agrees with the
    64-bit index arithmetic of the unmarked kernel on every value the kernel uses: sums, differences and products
    are exact, an unsigned range test of a possibly negative padded coordinate means the same thing, a zero
    extension of a selected (non-negative) offset is that offset, and alignment tests and shared addresses need only
    the low 32 bits of their pointers. They concern integer values only; they add no floating or device hypothesis. *)
From Stdlib Require Import ZArith.ZArith Lia.
Open Scope Z_scope.

Definition narrow_modulus := 4294967296.
Definition narrow_headroom := 1073741824.

(** Wrapped 32-bit arithmetic on values in [(-2^30, 2^30)] is exact (as a signed 32-bit value). *)
Definition narrow_signed v := let w:=v mod narrow_modulus in if w <? 2147483648 then w else w-narrow_modulus.
Lemma narrow_signed_exact : forall v, -narrow_headroom<=v<narrow_headroom -> narrow_signed v=v.
Proof.
  intros v Range;unfold narrow_signed,narrow_modulus,narrow_headroom in *.
  destruct (Z_le_dec 0 v) as [Positive|Negative].
  - rewrite Z.mod_small by lia;destruct (v <? 2147483648) eqn:Small;[reflexivity|apply Z.ltb_ge in Small;lia].
  - replace (v mod 4294967296) with (v+4294967296).
    + destruct (v+4294967296 <? 2147483648) eqn:Small;[apply Z.ltb_lt in Small;lia|ring].
    + replace v with ((v+4294967296)+(-1)*4294967296) at 2 by ring.
      rewrite Z.mod_add by lia;rewrite Z.mod_small by lia;reflexivity.
Qed.
Lemma narrow_add_exact : forall a b,
  -narrow_headroom<=a+b<narrow_headroom -> narrow_signed (a+b)=a+b.
Proof. intros;apply narrow_signed_exact;assumption. Qed.
Lemma narrow_mul_exact : forall a b,
  -narrow_headroom<=a*b<narrow_headroom -> narrow_signed (a*b)=a*b.
Proof. intros;apply narrow_signed_exact;assumption. Qed.
(** Wrapping commutes with the operations, so an intermediate may wrap as long as the value used is in range. *)
Lemma narrow_add_wraps : forall a b,
  (a mod narrow_modulus+b mod narrow_modulus) mod narrow_modulus=(a+b) mod narrow_modulus.
Proof. intros;unfold narrow_modulus;rewrite <- Z.add_mod by lia;reflexivity. Qed.
Lemma narrow_mul_wraps : forall a b,
  ((a mod narrow_modulus)*(b mod narrow_modulus)) mod narrow_modulus=(a*b) mod narrow_modulus.
Proof. intros;unfold narrow_modulus;rewrite <- Z.mul_mod by lia;reflexivity. Qed.

(** The unsigned border test of a padded coordinate: [value <u width] in 32 bits iff [0 <= value < width]. *)
Lemma narrow_unsigned_border : forall value width,
  -narrow_headroom<=value<narrow_headroom -> 0<=width<narrow_headroom ->
  (value mod narrow_modulus<width <-> 0<=value<width).
Proof.
  intros value width Value Width;unfold narrow_modulus,narrow_headroom in *.
  destruct (Z_le_dec 0 value) as [Positive|Negative].
  - rewrite Z.mod_small by lia;lia.
  - assert (Shift:value mod 4294967296=(value+4294967296) mod 4294967296).
    { replace value with ((value+4294967296)+(-1)*4294967296) at 1 by ring.
      rewrite Z.mod_add by lia;reflexivity. }
    rewrite Shift,Z.mod_small by lia;lia.
Qed.
(** The 64-bit unmarked kernel's test on the same value (modulus 2^64) agrees with it. *)
Lemma narrow_unsigned_border_wide : forall value width,
  -narrow_headroom<=value<narrow_headroom -> 0<=width<narrow_headroom ->
  (value mod 18446744073709551616<width <-> value mod narrow_modulus<width).
Proof.
  intros value width Value Width.
  rewrite narrow_unsigned_border by assumption;unfold narrow_headroom in *.
  destruct (Z_le_dec 0 value) as [Positive|Negative].
  - rewrite Z.mod_small by lia;lia.
  - assert (Shift:value mod 18446744073709551616=(value+18446744073709551616) mod 18446744073709551616).
    { replace value with ((value+18446744073709551616)+(-1)*18446744073709551616) at 1 by ring.
      rewrite Z.mod_add by lia;reflexivity. }
    rewrite Shift,Z.mod_small by lia;lia.
Qed.

(** Zero extension of a selected offset: the select yields either the in-range offset or 0. *)
Lemma narrow_extend_selected : forall (ok:bool) offset,
  0<=offset<narrow_headroom -> (if ok then offset else 0) mod narrow_modulus=(if ok then offset else 0).
Proof. intros [|] offset Range;unfold narrow_modulus,narrow_headroom in *;rewrite Z.mod_small by lia;reflexivity. Qed.

(** Alignment tests use the low 32 bits of a pointer. *)
Lemma narrow_pointer_low_alignment : forall pointer offset k,
  0<k -> 4294967296 mod k=0 ->
  ((pointer mod narrow_modulus)+offset) mod k=(pointer+offset) mod k.
Proof.
  intros pointer offset k Positive Divides;unfold narrow_modulus.
  pose proof (Z.div_mod pointer 4294967296 ltac:(lia)) as Parts.
  apply Z.mod_divide in Divides as [c C];[|lia].
  assert (Eq:pointer+offset=(pointer mod 4294967296+offset)+(pointer/4294967296*c)*k).
  { rewrite <- Z.mul_assoc,<- C;lia. }
  rewrite Eq.
  rewrite Z.mod_add by lia;reflexivity.
Qed.
Lemma narrow_pointer_low_alignment_16 : forall pointer offset,
  ((pointer mod narrow_modulus)+offset) mod 16=(pointer+offset) mod 16.
Proof. intros;apply narrow_pointer_low_alignment;[lia|reflexivity]. Qed.
Lemma narrow_pointer_low_alignment_8 : forall pointer offset,
  ((pointer mod narrow_modulus)+offset) mod 8=(pointer+offset) mod 8.
Proof. intros;apply narrow_pointer_low_alignment;[lia|reflexivity]. Qed.
(** A shared-memory address below 2^32 (a 48 KiB block window) is its low 32 bits, and adding an in-range staged
    offset keeps it exact. *)
Lemma narrow_shared_address : forall pointer offset,
  0<=pointer -> 0<=offset -> pointer+offset<narrow_modulus ->
  ((pointer mod narrow_modulus)+offset) mod narrow_modulus=pointer+offset.
Proof. intros;unfold narrow_modulus in *;rewrite (Z.mod_small pointer) by lia;apply Z.mod_small;lia. Qed.

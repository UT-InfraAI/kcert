(** The guard comparison of the single-pass TF32 GEMM kernel (emit/Tf32MmaGemmPrinter.v).

    The machine guard of spec/machine/Tf32MmaGemm.v ([tm_guardb]) requires the declared rounding of every
    staged word to have magnitude bits below [tc_limit] ([|rna w| < 2^56]; the canonical NaN fails). The
    printed kernel folds the magnitudes of the raw fragment words and compares the maximum with
    [tm_raw_limit] ([0x5B7FF000]). [tm_raw_guard_exact] shows that the two tests agree on every 32-bit word, so
    the printed comparison decides the machine guard. [tm_rounded_guard_admits_nan] records why the rounded
    word [(w + 0x1000) & 0xffffe000] (the integer pair the kernel feeds to the instructions) cannot be tested
    instead: for the NaN word [0x7ffff580] it is [-0], which the comparison admits, while the machine guard
    refuses the word. The correspondence between this comparison and the printed instructions (the
    NaN-propagating maximum, the vote) stays inside the external printer boundary. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
Open Scope Z_scope.

(** [0x5B7FF000]: the smallest magnitude whose declared rounding reaches [tc_limit = 0x5B800000]. *)
Definition tm_raw_limit : Z := 1535111168.
Definition tm_raw_smallb (w:Z) := Z.land w tf32_magnitude_mask <? tm_raw_limit.

Theorem tm_raw_guard_exact : forall w,0<=w<2^32 -> tc_smallb (tf32_rna_word w)=tm_raw_smallb w.
Proof.
  intros w Hw;unfold tm_raw_smallb,tc_smallb,tf32_rna_word,tf32_nan_wordb.
  rewrite !tf32_land_magnitude.
  pose proof (Z.div_mod w (2^31) ltac:(lia)) as Dw.
  pose proof (Z.mod_pos_bound w (2^31) ltac:(lia)) as Bm.
  set (m:=w mod 2^31) in *;set (q:=w/2^31) in *.
  assert (Q:0<=q<=1) by (unfold q;split;[apply Z.div_pos;lia|apply Z.lt_succ_r,Z.div_lt_upper_bound;lia]).
  unfold tf32_infinity_bits,tf32_canonical_nan,tc_limit,tm_raw_limit.
  destruct (Z.ltb_spec 2139095040 m) as [Nan|Num].
  - change (2143289344 mod 2^31 <? 1535115264) with false.
    symmetry;apply Z.ltb_ge;lia.
  - pose proof (Z.div_mod (m+4096) 8192 ltac:(lia)) as Da.
    pose proof (Z.mod_pos_bound (m+4096) 8192 ltac:(lia)) as Br.
    set (a:=(m+4096)/8192) in *;set (r:=(m+4096) mod 8192) in *.
    unfold tf32_half_unit.
    assert (Xr:(w+4096) mod 8192=r).
    { symmetry;apply (Z.mod_unique _ _ (262144*q+a));[left;lia|change (2^31) with 2147483648 in Dw;lia]. }
    rewrite tf32_land_keep,Xr by (change (2^31) with 2147483648 in *;change (2^32) with 4294967296 in *;lia).
    assert (Xm:(w+4096-r) mod 2^31=8192*a).
    { symmetry;apply (Z.mod_unique _ _ q);change (2^31) with 2147483648 in *;[left;lia|lia]. }
    rewrite Xm.
    destruct (Z.ltb_spec (8192*a) 1535115264),(Z.ltb_spec m 1535111168);try reflexivity;lia.
Qed.

(** The rounded word of the NaN [0x7ffff580] is [-0]: a comparison on rounded words admits it. *)
Lemma tm_rounded_guard_admits_nan :
  tf32_nan_wordb 2147480960=true /\
  Z.land (2147480960+tf32_half_unit) tf32_keep_mask=2147483648 /\
  (Z.land (Z.land (2147480960+tf32_half_unit) tf32_keep_mask) tf32_magnitude_mask <? tc_limit)=true /\
  tc_smallb (tf32_rna_word 2147480960)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

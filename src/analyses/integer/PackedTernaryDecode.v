(** Shared arithmetic foundation for packed ternary integer dots.
    These lemmas establish byte decode and modular fold algebra. They do not
    certify an instruction-selection pass, shuffle execution, or a launch. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia Sorting.Permutation.
Import ListNotations.
Open Scope Z_scope.

Definition ternary_code_word a b c d := a + 256*b + 65536*c + 16777216*d.
Definition ternary_native_decode word :=
  Z.lxor ((Z.lor word 2155905152 - 33686018) mod 4294967296) 2155905152.
Definition ternary_signed_byte word shift :=
  let raw := Z.shiftr word shift mod 256 in
  if raw <? 128 then raw else raw-256.
Definition ternary_code_domain := map Z.of_nat (seq 0 4).
Definition ternary_decode_check :=
  forallb (fun a => forallb (fun b => forallb (fun c => forallb (fun d =>
    let decoded := ternary_native_decode (ternary_code_word a b c d) in
    (ternary_signed_byte decoded 0 =? a-2) &&
    (ternary_signed_byte decoded 8 =? b-2) &&
    (ternary_signed_byte decoded 16 =? c-2) &&
    (ternary_signed_byte decoded 24 =? d-2))
    ternary_code_domain) ternary_code_domain) ternary_code_domain) ternary_code_domain.

Lemma ternary_decode_checked : ternary_decode_check = true.
Proof. vm_compute; reflexivity. Qed.

Lemma ternary_code_domain_complete : forall code,
  0 <= code < 4 -> In code ternary_code_domain.
Proof.
  intros code Bound; unfold ternary_code_domain; apply in_map_iff.
  exists (Z.to_nat code); split.
  - rewrite Z2Nat.id by lia; reflexivity.
  - apply in_seq; lia.
Qed.

Theorem ternary_decode_four_signed_bytes : forall a b c d,
  0 <= a < 4 -> 0 <= b < 4 -> 0 <= c < 4 -> 0 <= d < 4 ->
  let decoded := ternary_native_decode (ternary_code_word a b c d) in
  ternary_signed_byte decoded 0 = a-2 /\
  ternary_signed_byte decoded 8 = b-2 /\
  ternary_signed_byte decoded 16 = c-2 /\
  ternary_signed_byte decoded 24 = d-2.
Proof.
  intros a b c d A B C D.
  pose proof ternary_decode_checked as Checked; unfold ternary_decode_check in Checked.
  apply forallb_forall with (x:=a) in Checked; [|apply ternary_code_domain_complete; exact A].
  apply forallb_forall with (x:=b) in Checked; [|apply ternary_code_domain_complete; exact B].
  apply forallb_forall with (x:=c) in Checked; [|apply ternary_code_domain_complete; exact C].
  apply forallb_forall with (x:=d) in Checked; [|apply ternary_code_domain_complete; exact D].
  cbv zeta in Checked |- *.
  repeat rewrite Bool.andb_true_iff in Checked.
  repeat rewrite Z.eqb_eq in Checked.
  tauto.
Qed.

Theorem ternary_product_headroom : forall activation code,
  -128 <= activation <= 127 -> 0 <= code < 4 ->
  -256 <= activation*(code-2) <= 256.
Proof. intros; nia. Qed.

Theorem ternary_eight_shape_headroom : forall k sum,
  0 <= k <= 10240 -> -256*k <= sum <= 256*k ->
  -(2^31) <= sum < 2^31.
Proof. intros; lia. Qed.

Definition ternary_i32_add a b := (a+b) mod 4294967296.
Fixpoint ternary_i32_fold terms initial := match terms with
  | [] => initial mod 4294967296
  | term::following => ternary_i32_fold following (ternary_i32_add initial term)
  end.

Theorem ternary_i32_add_associative : forall a b c,
  ternary_i32_add (ternary_i32_add a b) c = ternary_i32_add a (ternary_i32_add b c).
Proof.
  intros; unfold ternary_i32_add.
  rewrite Z.add_mod_idemp_l, Z.add_mod_idemp_r by lia.
  f_equal; lia.
Qed.

Theorem ternary_i32_add_commutative : forall a b,
  ternary_i32_add a b = ternary_i32_add b a.
Proof. intros; unfold ternary_i32_add; rewrite Z.add_comm; reflexivity. Qed.

Theorem ternary_i32_fold_sum : forall terms initial,
  ternary_i32_fold terms initial = (initial + fold_right Z.add 0 terms) mod 4294967296.
Proof.
  induction terms as [|term following IH]; intros initial; cbn.
  - rewrite Z.add_0_r; reflexivity.
  - rewrite IH; unfold ternary_i32_add; rewrite Z.add_mod_idemp_l by lia.
    f_equal; lia.
Qed.

Lemma ternary_sum_permutation : forall first second,
  Permutation first second -> fold_right Z.add 0 first = fold_right Z.add 0 second.
Proof. intros first second P; induction P; cbn; lia. Qed.

Theorem ternary_i32_fold_permutation : forall first second initial,
  Permutation first second -> ternary_i32_fold first initial = ternary_i32_fold second initial.
Proof.
  intros first second initial P; rewrite !ternary_i32_fold_sum.
  rewrite (ternary_sum_permutation first second P); reflexivity.
Qed.

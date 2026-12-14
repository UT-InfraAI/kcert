(** Recover each row of the numerical model from the preceding stage's stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Spec.numerics Require Import PolicyOperations PolicySelection PolicyBracket.
From Kcert.Policies.kernelbench_softmax.online Require Import NumericalPolicy SourceMemory SourceWords SourceCombine SourcePartial.
Open Scope Z_scope.

Definition row_words cfg m id width row (values:nat->Z) :=
  forall c, Z.of_nat c < width -> flat_word cfg m id (row*width + Z.of_nat c) = values c.

Lemma prefix_active : forall cfg initial id f limit m j, output_prefix cfg initial id f limit m ->
  0 <= j < limit -> flat_word cfg m id j = f j.
Proof.
  intros * P J; rewrite P, Nat.eqb_refl, (proj2 (Z.leb_le 0 j)), (proj2 (Z.ltb_lt j limit)) by lia; reflexivity.
Qed.
Lemma row_words_frame : forall cfg initial id f n m other width row values,
  output_prefix cfg initial id f n m -> other <> id -> row_words cfg initial other width row values ->
  row_words cfg m other width row values.
Proof. intros * P Other Words c C; rewrite (prefix_frame _ _ _ _ _ _ _ _ P Other); auto. Qed.

Lemma combine_output_row : forall k cfg initial rows m r values,
  output_prefix cfg initial (combine_destination k) (combine_point k cfg initial) (rows*column_count k) m ->
  0<=r<rows ->
  (forall c, Z.of_nat c < column_count k -> combine_result k cfg initial r (Z.of_nat c) = values c) ->
  row_words cfg m (combine_destination k) (column_count k) r values.
Proof.
  intros * P R Model c C. rewrite (prefix_active _ _ _ _ _ _ _ P) by nia.
  rewrite combine_coordinate by lia. auto.
Qed.

Local Opaque packet_at softmax_partial.
Lemma partial_output_row : forall cfg initial rows m r, partial_prefix cfg initial (rows*1536) m ->
  0<=r<rows ->
  row_words cfg m 1 1536 r (softmax_pm 16 16 24 64 (row_input cfg initial r)) /\
  row_words cfg m 2 1536 r (softmax_ps 16 16 24 64 (row_input cfg initial r)).
Proof.
  intros * P R.
  assert (Width: softmax_columns 16 24 64 = 24576%nat) by (vm_compute; reflexivity).
  split; intros c C; rewrite P;
    assert (B:0 <= r*1536+Z.of_nat c < rows*1536) by lia;
    rewrite (proj2 (Z.leb_le _ _) (proj1 B)),(proj2 (Z.ltb_lt _ _) (proj2 B));
    rewrite (packet_coordinate cfg initial r (Z.of_nat c) ltac:(lia));
    unfold packet_state, softmax_pm, softmax_ps; rewrite Width,Nat2Z.id; reflexivity.
Qed.

Lemma strided_word : forall cfg m id pitch row values n stride c,
  row_words cfg m id pitch row values -> Z.of_nat n*Z.of_nat stride+Z.of_nat c<pitch ->
  flat_word cfg m id (row*pitch+Z.of_nat n*Z.of_nat stride+Z.of_nat c) = values (n*stride+c)%nat.
Proof.
  intros * Words Range; specialize (Words (n*stride+c)%nat).
  rewrite Nat2Z.inj_add,Nat2Z.inj_mul in Words. rewrite <-Z.add_assoc; auto.
Qed.
Lemma singleton_word : forall cfg m id row w, row_words cfg m id 1 row (fun _=>w) -> flat_word cfg m id row=w.
Proof. intros * Words; specialize (Words O ltac:(lia)); now rewrite Z.mul_1_r,Z.add_0_r in Words. Qed.

Local Notation pm := (softmax_pm 16 16 24 64).
Local Notation ps := (softmax_ps 16 16 24 64).
Local Notation q := (softmax_q 16 16 24 64).
Local Notation maximum := (softmax_maximum 16 16 24 64).
Local Notation t := (softmax_t 16 16 24 64).
Local Notation inverse := (softmax_inverse 16 16 24 64).
Local Opaque softmax_pm softmax_ps flat_word policy_binary policy_max_step policy_exp.

Lemma rowmax_a_model : forall cfg m r x, row_words cfg m 1 1536 r (pm x) -> forall c, Z.of_nat c < 64 ->
  combine_result MaxColumns cfg m r (Z.of_nat c) = (q x) c.
Proof.
  intros cfg m r x Words c C.
  assert (Fold : forall n, (n<=24)%nat -> combine_fold MaxColumns cfg m r (Z.of_nat c) n =
    policy_max_fold policy_negative_infinity n (fun j=>(pm x) (j*64+c)%nat)).
  { induction n; intros N; [reflexivity|].
    cbn [combine_fold policy_max_fold combine_step row_pitch column_count].
    rewrite IHn by lia. f_equal. apply (strided_word cfg m 1 1536 r (pm x) n 64 c Words). lia. }
  exact (Fold 24%nat (Nat.le_refl _)).
Qed.

Lemma rowmax_b_model : forall cfg m r x, row_words cfg m 3 64 r (q x) -> forall c, Z.of_nat c < 1 ->
  combine_result MaxRow cfg m r (Z.of_nat c) = (maximum x).
Proof.
  intros cfg m r x Words c C. assert (c=O) by lia; subst c.
  assert (Fold : forall n, (n<=64)%nat -> combine_fold MaxRow cfg m r 0 n =
    policy_max_fold policy_negative_infinity n (q x)).
  { induction n; intros N; [reflexivity|].
    cbn [combine_fold policy_max_fold combine_step row_pitch column_count].
    rewrite IHn by lia. f_equal. rewrite Z.mul_1_r,Z.add_0_r. apply Words; lia. }
  exact (Fold 64%nat (Nat.le_refl _)).
Qed.

Lemma sum_a_model : forall cfg m r x, row_words cfg m 1 1536 r (pm x) -> row_words cfg m 2 1536 r (ps x) ->
  flat_word cfg m 4 r = (maximum x) -> forall c, Z.of_nat c < 64 ->
  combine_result SumColumns cfg m r (Z.of_nat c) = (t x) c.
Proof.
  intros cfg m r x P S Max c C.
  assert (Fold : forall n, (n<=24)%nat -> combine_fold SumColumns cfg m r (Z.of_nat c) n =
    policy_fold_add 0 n (fun j=>softmax_scaled 16 16 24 64 x (j*64+c)%nat)).
  { induction n; intros N; [reflexivity|].
    cbn [combine_fold policy_fold_add combine_step row_pitch column_count].
    rewrite IHn by lia. rewrite Max.
    pose proof (strided_word cfg m 1 1536 r (pm x) n 64 c P ltac:(change (Z.of_nat 64) with 64;lia)) as MaxWord.
    pose proof (strided_word cfg m 2 1536 r (ps x) n 64 c S ltac:(change (Z.of_nat 64) with 64;lia)) as SumWord.
    change (Z.of_nat 64) with 64 in MaxWord,SumWord. rewrite MaxWord,SumWord; reflexivity. }
  exact (Fold 24%nat (Nat.le_refl _)).
Qed.

Lemma sum_b_model : forall cfg m r x, row_words cfg m 5 64 r (t x) -> forall c, Z.of_nat c < 1 ->
  combine_result InvertRow cfg m r (Z.of_nat c) = (inverse x).
Proof.
  intros cfg m r x Words c C. assert (c=O) by lia; subst c.
  assert (Fold : forall n, (n<=64)%nat -> combine_fold InvertRow cfg m r 0 n = policy_fold_add 0 n (t x)).
  { induction n; intros N; [reflexivity|].
    cbn [combine_fold policy_fold_add combine_step row_pitch column_count].
    rewrite IHn by lia. rewrite Z.mul_1_r,Z.add_0_r,Words by lia. reflexivity. }
  unfold combine_result,softmax_inverse; rewrite Fold by (cbn; lia); reflexivity.
Qed.

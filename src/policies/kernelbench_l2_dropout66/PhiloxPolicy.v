(** Indexing and reservation for the aligned, contiguous FP32 CUDA vec4 case. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Policies.kernelbench_l2_dropout Require Import ChainPolicy.
Open Scope Z_scope.

Definition l2_dropout_lane (i : Z) := i mod 4.
Definition l2_dropout_subsequence (i threads : Z) := (i / 4) mod threads.
Definition l2_dropout_draw (i threads : Z) := (i / 4) / threads.

Lemma l2_dropout_66_reservation :
  l2drop_threads (128 * 16384) = 221184 /\
  l2drop_reservation (128 * 16384) = 12.
Proof. vm_compute; auto. Qed.

Theorem l2_dropout_vec4_address : forall i threads,
  0 <= i -> 0 < threads ->
  let lane := l2_dropout_lane i in
  let subsequence := l2_dropout_subsequence i threads in
  let draw := l2_dropout_draw i threads in
  0 <= lane < 4 /\ 0 <= subsequence < threads /\
  i = 4 * (threads * draw + subsequence) + lane.
Proof.
  intros i threads I T; cbn zeta.
  unfold l2_dropout_lane, l2_dropout_subsequence, l2_dropout_draw.
  pose proof (Z.div_mod i 4 ltac:(lia)) as I4.
  pose proof (Z.div_mod (i / 4) threads ltac:(lia)) as IT.
  pose proof (Z.mod_pos_bound i 4 ltac:(lia)) as L.
  pose proof (Z.mod_pos_bound (i / 4) threads T) as S.
  lia.
Qed.

Theorem l2_dropout_offset_group : forall old draws,
  0 <= old -> 0 <= draws ->
  (old + 4 * draws) / 4 = old / 4 + draws.
Proof.
  intros old draws O D; replace (4 * draws) with (draws * 4) by lia.
  rewrite Z.div_add by lia; reflexivity.
Qed.

Record l2_philox_words := {
  l2_philox_x : Z;
  l2_philox_y : Z;
  l2_philox_z : Z;
  l2_philox_w : Z
}.

Definition l2_philox_low (x : Z) := Z.land x (2 ^ 32 - 1).
Definition l2_philox_high (x : Z) := Z.shiftr x 32.

Definition l2_philox_round (key0 key1 : Z) (state : l2_philox_words) : l2_philox_words :=
  let product0 := 3528531795 * l2_philox_x state in
  let product1 := 3449720151 * l2_philox_z state in
  {| l2_philox_x := Z.lxor (Z.lxor (l2_philox_high product1) (l2_philox_y state)) key0;
     l2_philox_y := l2_philox_low product1;
     l2_philox_z := Z.lxor (Z.lxor (l2_philox_high product0) (l2_philox_w state)) key1;
     l2_philox_w := l2_philox_low product0 |}.

Fixpoint l2_philox_rounds (rounds : nat) (key0 key1 : Z)
  (state : l2_philox_words) : l2_philox_words :=
  match rounds with
  | O => state
  | S rest =>
      l2_philox_rounds rest (l2_philox_low (key0 + 2654435769))
        (l2_philox_low (key1 + 3144134277)) (l2_philox_round key0 key1 state)
  end.

Definition l2_philox (seed counter subsequence : Z) : l2_philox_words :=
  l2_philox_rounds 10 (l2_philox_low seed) (l2_philox_high seed)
    {| l2_philox_x := l2_philox_low counter; l2_philox_y := l2_philox_high counter;
       l2_philox_z := l2_philox_low subsequence; l2_philox_w := l2_philox_high subsequence |}.

Lemma l2_philox_known_vector :
  l2_philox 0 0 0 =
    {| l2_philox_x := 1713891541; l2_philox_y := 3781805453;
       l2_philox_z := 3159862348; l2_philox_w := 2600524760 |}.
Proof. vm_compute; reflexivity. Qed.

(** In the top uint32 binade the FP32 conversion rounds to multiples of 256.
    The neighboring mantissa below the rounded 0.8 word is even. *)
Definition l2_dropout_uint32_top_mantissa (word : Z) : Z :=
  let mantissa := word / 256 in
  let remainder := word mod 256 in
  if (remainder <? 128) || ((remainder =? 128) && Z.even mantissa)
  then mantissa
  else mantissa + 1.

Lemma l2_dropout_top_mantissa_threshold : forall word,
  (l2_dropout_uint32_top_mantissa word < 13421773) <-> word < 3435973761.
Proof.
  intros word; unfold l2_dropout_uint32_top_mantissa.
  pose proof (Z.div_mod word 256 ltac:(lia)) as Decomp.
  pose proof (Z.mod_pos_bound word 256 ltac:(lia)) as Bounds.
  destruct (Z.lt_trichotomy (word / 256) 13421772) as [Lower | [Neighbor | Higher]].
  - destruct (_ || _)%bool; lia.
  - rewrite Neighbor; simpl.
    destruct (Z.ltb_spec (word mod 256) 128) as [L | L]; simpl; [lia |].
    destruct (Z.eqb_spec (word mod 256) 128); simpl; lia.
  - destruct (_ || _)%bool; lia.
Qed.

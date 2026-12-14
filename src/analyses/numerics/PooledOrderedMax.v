(** Pooling packets preserve the source maximum's raw-word selections. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Reals.Reals Floats.SpecFloat Lra.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingConversions.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingUnits PolicyOperations PolicySelection.
Import ListNotations.

Definition pool_left_unordered {word : Type} (le_word : word -> word -> bool)
    (is_nan : word -> bool) :=
  forall x y, is_nan x = true -> le_word x y = false.

Definition pool_right_unordered {word : Type} (le_word : word -> word -> bool)
    (is_nan : word -> bool) :=
  forall x y, is_nan y = true -> le_word x y = false.

Definition pool_transitive {word : Type} (le_word : word -> word -> bool) :=
  forall x y z, le_word x y = true -> le_word y z = true -> le_word x z = true.

Definition pool_total_on_numbers {word : Type} (le_word : word -> word -> bool)
    (is_nan : word -> bool) :=
  forall x y, is_nan x = false -> is_nan y = false ->
    le_word x y = true \/ le_word y x = true.

Definition pool_maximum_step {word : Type} (le_word : word -> word -> bool) acc value :=
  if le_word value acc then acc else value.

Lemma pool_maximum_resets {word : Type} (le_word : word -> word -> bool) is_nan :
  pool_left_unordered le_word is_nan -> forall acc value,
    is_nan value = true -> pool_maximum_step le_word acc value = value.
Proof. intros Left acc value NaN; unfold pool_maximum_step; now rewrite (Left value acc NaN). Qed.

Lemma pool_maximum_associate {word : Type} (le_word : word -> word -> bool) is_nan :
  pool_right_unordered le_word is_nan -> pool_transitive le_word ->
  pool_total_on_numbers le_word is_nan ->
  forall x y, is_nan x = false -> is_nan y = false -> forall acc,
    pool_maximum_step le_word (pool_maximum_step le_word acc x) y =
    pool_maximum_step le_word acc (pool_maximum_step le_word x y).
Proof.
  intros Right Transitive Total x y X Y acc. unfold pool_maximum_step.
  destruct (is_nan acc) eqn:A.
  { rewrite (Right x acc A).
    destruct (le_word y x); now rewrite (Right _ acc A). }
  destruct (le_word y x) eqn:YX.
  - destruct (le_word x acc) eqn:XA.
    + now rewrite (Transitive y x acc YX XA).
    + now rewrite YX.
  - destruct (le_word x acc) eqn:XA; [reflexivity|].
    rewrite YX.
    destruct (le_word y acc) eqn:YA; [|reflexivity].
    destruct (Total x y X Y) as [XY|F]; [|congruence].
    pose proof (Transitive x y acc XY YA); congruence.
Qed.

Lemma pool_non_nan_selection {word : Type} (le_word : word -> word -> bool) is_nan :
  forall x y, is_nan x = false -> is_nan y = false ->
  is_nan (pool_maximum_step le_word x y) = false.
Proof. intros x y X Y; unfold pool_maximum_step; now destruct (le_word y x). Qed.

Lemma pool_maximum_fold_associate {word : Type} (le_word : word -> word -> bool) is_nan :
  pool_right_unordered le_word is_nan -> pool_transitive le_word ->
  pool_total_on_numbers le_word is_nan ->
  forall words, Forall (fun value => is_nan value = false) words ->
    forall acc initial, is_nan initial = false ->
    fold_left (pool_maximum_step le_word) words (pool_maximum_step le_word acc initial)
    = pool_maximum_step le_word acc (fold_left (pool_maximum_step le_word) words initial).
Proof.
  intros Right Transitive Total words Words.
  induction Words as [|value rest Value Rest IH]; intros acc initial Initial; cbn.
  - reflexivity.
  - rewrite (pool_maximum_associate le_word is_nan) by assumption.
    apply IH. now apply pool_non_nan_selection.
Qed.

Lemma pool_maximum_after_nan {word : Type} (le_word : word -> word -> bool) is_nan :
  pool_left_unordered le_word is_nan ->
  forall words, existsb is_nan words = true -> forall acc initial,
    fold_left (pool_maximum_step le_word) words acc =
    fold_left (pool_maximum_step le_word) words initial.
Proof.
  intros Left; induction words as [|value rest IH]; intros HasNaN acc initial; [discriminate|].
  cbn [existsb] in HasNaN. cbn [fold_left].
  destruct (is_nan value) eqn:NaN.
  - now rewrite !(pool_maximum_resets le_word is_nan Left _ value NaN).
  - cbn in HasNaN. now apply IH.
Qed.

Definition pool_maximum_packet {word : Type} (le_word : word -> word -> bool) is_nan words :=
  match words with
  | [] => None
  | first :: rest => Some (existsb is_nan words, fold_left (pool_maximum_step le_word) rest first)
  end.

Definition pool_apply_packet {word : Type} (le_word : word -> word -> bool) acc packet :=
  match packet with
  | None => acc
  | Some (true, value) => value
  | Some (false, value) => pool_maximum_step le_word acc value
  end.

Theorem pool_packet_matches_source {word : Type} (le_word : word -> word -> bool) is_nan :
  pool_left_unordered le_word is_nan -> pool_right_unordered le_word is_nan ->
  pool_transitive le_word -> pool_total_on_numbers le_word is_nan ->
  forall words acc,
    pool_apply_packet le_word acc (pool_maximum_packet le_word is_nan words) =
    fold_left (pool_maximum_step le_word) words acc.
Proof.
  intros Left Right Transitive Total [|first rest] acc; [reflexivity|].
  cbn [pool_maximum_packet]. destruct (existsb is_nan (first :: rest)) eqn:HasNaN.
  - cbn [pool_apply_packet fold_left]. cbn [existsb] in HasNaN.
    destruct (is_nan first) eqn:First.
    + now rewrite (pool_maximum_resets le_word is_nan Left acc first First).
    + cbn in HasNaN. now apply (pool_maximum_after_nan le_word is_nan Left).
  - cbn [pool_apply_packet fold_left]. cbn [existsb] in HasNaN.
    apply orb_false_iff in HasNaN as [First Rest].
    symmetry. apply (pool_maximum_fold_associate le_word is_nan Right Transitive Total); [|assumption].
    apply Forall_forall. intros item In.
    destruct (is_nan item) eqn:Item; [|reflexivity].
    assert (existsb is_nan rest = true) by (apply existsb_exists; now exists item).
    congruence.
Qed.

Theorem pool_packets_preserve_raw_maximum {word : Type} (le_word : word -> word -> bool) is_nan :
  pool_left_unordered le_word is_nan -> pool_right_unordered le_word is_nan ->
  pool_transitive le_word -> pool_total_on_numbers le_word is_nan ->
  forall packets acc,
    fold_left (pool_apply_packet le_word) (map (pool_maximum_packet le_word is_nan) packets) acc =
    fold_left (pool_maximum_step le_word) (concat packets) acc.
Proof.
  intros Left Right Transitive Total packets.
  induction packets as [|packet rest IH]; intro acc; cbn [map concat fold_left]; [reflexivity|].
  now rewrite (pool_packet_matches_source le_word is_nan Left Right Transitive Total), IH, fold_left_app.
Qed.

Local Open Scope R_scope.

Inductive pool_fp32_rank :=
  | BelowFinite | FiniteRank (value:R) | AboveFinite.

Definition pool_rank_le left right :=
  match left,right with
  | BelowFinite,_ | _,AboveFinite=>True
  | FiniteRank x,FiniteRank y=>x<=y
  | _,_=>False
  end.

Definition pool_word_rank word :=
  if floating_raw_validb Binary32 word then
    match floating_compute_decode Binary32 word with
    | S754_nan=>None
    | S754_infinity true=>Some BelowFinite
    | S754_infinity false=>Some AboveFinite
    | _=>Some (FiniteRank (fp32_word_real word))
    end
  else None.

Definition pool_fp32_unordered word :=
  match pool_word_rank word with None=>true | Some _=>false end.
Definition pool_fp32_ole := policy_compare FloatOrderedLessEqual.

Lemma pool_rank_relation : forall x y,
  match pool_word_rank x,pool_word_rank y with
  | Some rx,Some ry=>pool_fp32_ole x y=true <-> pool_rank_le rx ry
  | _,_=>pool_fp32_ole x y=false
  end.
Proof.
  intros x y. unfold pool_word_rank.
  destruct (floating_raw_validb Binary32 x) eqn:X,
    (floating_raw_validb Binary32 y) eqn:Y.
  2-4: unfold pool_fp32_ole,policy_compare,floating_compute_compare; rewrite X,Y;
       destruct (floating_compute_decode Binary32 x) as [sign|sign| |sign mant exponent];
       try destruct sign; reflexivity.
  pose proof (compute_decode_finite Binary32 x) as XFinite.
  pose proof (compute_decode_finite Binary32 y) as YFinite.
  destruct (floating_compute_decode Binary32 x) as [sx|sx| |sx mx ex] eqn:DX;
  destruct (floating_compute_decode Binary32 y) as [sy|sy| |sy my ey] eqn:DY;
    cbn [pool_rank_le] in *;
    try (apply policy_less_equal_real;
         [split;[now apply floating_raw_validb_spec|symmetry;exact XFinite]|
          split;[now apply floating_raw_validb_spec|symmetry;exact YFinite]]).
  all: unfold pool_fp32_ole,policy_compare,floating_compute_compare;
       rewrite X,Y,DX,DY; destruct sx || idtac; destruct sy || idtac;
       cbn [andb SFcompare floating_compare_result pool_rank_le]; intuition discriminate.
Qed.

Lemma pool_fp32_nan_left : forall x y,pool_fp32_unordered x=true -> pool_fp32_ole x y=false.
Proof.
  intros x y N. pose proof (pool_rank_relation x y) as R.
  unfold pool_fp32_unordered in N. destruct (pool_word_rank x);[discriminate|exact R].
Qed.

Lemma pool_fp32_nan_right : forall x y,pool_fp32_unordered y=true -> pool_fp32_ole x y=false.
Proof.
  intros x y N. pose proof (pool_rank_relation x y) as R.
  unfold pool_fp32_unordered in N. destruct (pool_word_rank y);[discriminate|].
  destruct (pool_word_rank x);exact R.
Qed.

Lemma pool_fp32_ole_transitive : forall x y z,
  pool_fp32_ole x y=true -> pool_fp32_ole y z=true -> pool_fp32_ole x z=true.
Proof.
  intros x y z XY YZ.
  pose proof (pool_rank_relation x y) as A.
  pose proof (pool_rank_relation y z) as B.
  pose proof (pool_rank_relation x z) as C.
  destruct (pool_word_rank x) as [rx|];[|congruence].
  destruct (pool_word_rank y) as [ry|];[|congruence].
  destruct (pool_word_rank z) as [rz|];[|congruence].
  apply A in XY. apply B in YZ. apply C.
  destruct rx,ry,rz;cbn [pool_rank_le] in *;tauto || lra.
Qed.

Lemma pool_fp32_ole_total : forall x y,
  pool_fp32_unordered x=false -> pool_fp32_unordered y=false ->
  or (pool_fp32_ole x y=true) (pool_fp32_ole y x=true).
Proof.
  intros x y X Y. unfold pool_fp32_unordered in X,Y.
  pose proof (pool_rank_relation x y) as A.
  pose proof (pool_rank_relation y x) as B.
  destruct (pool_word_rank x) as [rx|];[|discriminate].
  destruct (pool_word_rank y) as [ry|];[|discriminate].
  destruct rx,ry; cbn [pool_rank_le] in *; try tauto.
  destruct (Rle_dec value value0);[left;apply A|right;apply B];lra.
Qed.

Theorem pool_fp32_packets_preserve_raw_maximum : forall packets acc,
  fold_left (pool_apply_packet pool_fp32_ole)
    (map (pool_maximum_packet pool_fp32_ole pool_fp32_unordered) packets) acc =
  fold_left (pool_maximum_step pool_fp32_ole) (concat packets) acc.
Proof.
  exact (pool_packets_preserve_raw_maximum pool_fp32_ole pool_fp32_unordered
    pool_fp32_nan_left pool_fp32_nan_right pool_fp32_ole_transitive pool_fp32_ole_total).
Qed.

Lemma pool_fp32_unordered_matches_instruction : forall word,
  floating_raw_valid Binary32 word ->
  policy_compare FloatUnordered word word=pool_fp32_unordered word.
Proof.
  intros word Valid.
  apply floating_raw_validb_spec in Valid.
  unfold pool_fp32_unordered,pool_word_rank,policy_compare,floating_compute_compare.
  rewrite Valid. cbn [andb].
  destruct (floating_compute_decode Binary32 word) as [sign|sign| |sign mant exponent];
    try destruct sign;reflexivity.
Qed.

Lemma pool_packet_keeps_negative_zero_tie :
  fold_left (pool_apply_packet pool_fp32_ole)
    (map (pool_maximum_packet pool_fp32_ole pool_fp32_unordered)
      [[2147483648%Z];[0%Z]]) 4286578688%Z=2147483648%Z.
Proof. vm_compute;reflexivity. Qed.

Lemma pool_packet_resets_at_nan_and_preserves_final_payload :
  fold_left (pool_apply_packet pool_fp32_ole)
    (map (pool_maximum_packet pool_fp32_ole pool_fp32_unordered)
      [[1065353216%Z];[2143289351%Z;3212836864%Z]]) 4286578688%Z=3212836864%Z /\
  fold_left (pool_apply_packet pool_fp32_ole)
    (map (pool_maximum_packet pool_fp32_ole pool_fp32_unordered)
      [[1065353216%Z];[3212836864%Z;2143289365%Z]]) 4286578688%Z=2143289365%Z.
Proof. vm_compute;split;reflexivity. Qed.

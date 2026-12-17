(** * Derived Proofs for Trainium Systolic Layout, Tail-Tile Peeling, and Zero-Padding.

    All theorems in this module are derived without axioms or admitted proofs:
    - Stationary transpose bijection and exact dot-product equivalence
    - Static tail-tile peeling validity, completeness, and pairwise disjointness
    - [memset(0.0)] zero-padding NaN-hygiene (exact dot-product preservation)
    - Negative control showing untransposed stationary tiles disagree on
      non-symmetric matrices. *)

From Stdlib Require Import ZArith.ZArith Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.target Require Import TrnTensorEngine.
Import ListNotations.
Open Scope nat_scope.

(** ** Stationary transpose bijection and systolic dot-product equivalence *)

Theorem trn_stationary_transpose_involution : forall A m k,
  trn_stationary_transpose (trn_stationary_transpose A) m k = A m k.
Proof. reflexivity. Qed.

Theorem trn_stationary_transpose_dot_eq : forall kp A B m n,
  trn_systolic_dot kp (trn_stationary_transpose A) B m n =
  trn_logical_dot kp A B m n.
Proof. reflexivity. Qed.

(** ** Static tail-tile peeling *)

Definition trn_peel_tiles (dim step : nat) : list (nat * nat) :=
  if Nat.eqb step 0 then []
  else
    let full := dim / step in
    let rem := dim mod step in
    let full_tiles := map (fun i => (i * step, step)) (seq 0 full) in
    if Nat.eqb rem 0 then full_tiles
    else full_tiles ++ [(full * step, rem)].

Theorem trn_peel_tiles_valid : forall dim step s l,
  0 < step ->
  In (s, l) (trn_peel_tiles dim step) ->
  1 <= l <= step /\ s + l <= dim.
Proof.
  intros dim step s l Hstep Hin.
  unfold trn_peel_tiles in Hin.
  destruct (Nat.eqb_spec step 0) as [->|_]; [lia|].
  pose proof (Nat.div_mod dim step ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound dim step ltac:(lia)) as Hmod.
  destruct (Nat.eqb_spec (dim mod step) 0) as [Hrem|Hrem].
  - apply in_map_iff in Hin. destruct Hin as [i [Heq Hseq]].
    apply in_seq in Hseq. inversion Heq; subst. nia.
  - apply in_app_iff in Hin. destruct Hin as [Hfull|Htail].
    + apply in_map_iff in Hfull. destruct Hfull as [i [Heq Hseq]].
      apply in_seq in Hseq. inversion Heq; subst. nia.
    + cbn in Htail. destruct Htail as [Heq|[]].
      inversion Heq; subst. nia.
Qed.

Theorem trn_peel_tiles_complete : forall dim step x,
  0 < step ->
  x < dim ->
  exists s l, In (s, l) (trn_peel_tiles dim step) /\ s <= x < s + l.
Proof.
  intros dim step x Hstep Hx.
  unfold trn_peel_tiles.
  destruct (Nat.eqb_spec step 0) as [->|_]; [lia|].
  pose proof (Nat.div_mod dim step ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound dim step ltac:(lia)) as Hmod.
  pose proof (Nat.div_mod x step ltac:(lia)) as Hxdm.
  pose proof (Nat.mod_upper_bound x step ltac:(lia)) as Hxmod.
  destruct (Nat.lt_ge_cases (x / step) (dim / step)) as [Hlt|Hge].
  - exists ((x / step) * step), step. split.
    + destruct (Nat.eqb (dim mod step) 0).
      * apply in_map_iff. exists (x / step). split; [reflexivity|apply in_seq; lia].
      * apply in_app_iff. left. apply in_map_iff. exists (x / step). split; [reflexivity|apply in_seq; lia].
    + nia.
  - assert (Hq : x / step = dim / step) by nia.
    assert (Hrem : dim mod step <> 0) by nia.
    destruct (Nat.eqb_spec (dim mod step) 0) as [Hz|_]; [contradiction|].
    exists ((dim / step) * step), (dim mod step). split.
    + apply in_app_iff. right. left. reflexivity.
    + nia.
Qed.

Local Lemma nth_map_seq : forall {A : Type} (f : nat -> A) len i d,
  i < len ->
  nth i (map f (seq 0 len)) d = f i.
Proof.
  intros A f len i d Hi.
  rewrite nth_indep with (d' := f 0); [|rewrite length_map, length_seq; exact Hi].
  rewrite map_nth, seq_nth; [reflexivity|exact Hi].
Qed.

Theorem trn_peel_tiles_ordered : forall dim step i1 i2,
  0 < step ->
  i1 < i2 ->
  i2 < length (trn_peel_tiles dim step) ->
  let '(s1, l1) := nth i1 (trn_peel_tiles dim step) (0, 0) in
  let '(s2, l2) := nth i2 (trn_peel_tiles dim step) (0, 0) in
  s1 + l1 <= s2.
Proof.
  intros dim step i1 i2 Hstep Hlt Hlen.
  unfold trn_peel_tiles in *.
  destruct (Nat.eqb_spec step 0) as [->|_]; [lia|].
  set (full := dim / step) in *.
  set (rem := dim mod step) in *.
  destruct (Nat.eqb_spec rem 0) as [Hrem|Hrem].
  - rewrite length_map, length_seq in Hlen.
    rewrite !nth_map_seq by lia. nia.
  - rewrite length_app, length_map, length_seq in Hlen. cbn [length] in Hlen.
    rewrite app_nth1 by (rewrite length_map, length_seq; lia).
    rewrite nth_map_seq by lia.
    destruct (Nat.lt_ge_cases i2 full) as [Hi2|Hi2].
    + rewrite app_nth1 by (rewrite length_map, length_seq; lia).
      rewrite nth_map_seq by lia. nia.
    + rewrite app_nth2 by (rewrite length_map, length_seq; lia).
      rewrite length_map, length_seq.
      replace (i2 - full) with 0 by lia. cbn [nth]. nia.
Qed.

Theorem trn_peel_tiles_disjoint : forall dim step i1 i2 x,
  0 < step ->
  i1 <> i2 ->
  i1 < length (trn_peel_tiles dim step) ->
  i2 < length (trn_peel_tiles dim step) ->
  let '(s1, l1) := nth i1 (trn_peel_tiles dim step) (0, 0) in
  let '(s2, l2) := nth i2 (trn_peel_tiles dim step) (0, 0) in
  ~ (s1 <= x < s1 + l1 /\ s2 <= x < s2 + l2).
Proof.
  intros dim step i1 i2 x Hstep Hneq H1 H2.
  destruct (Nat.lt_ge_cases i1 i2) as [Hlt|Hge].
  - pose proof (trn_peel_tiles_ordered dim step i1 i2 Hstep Hlt H2) as Hord.
    destruct (nth i1 (trn_peel_tiles dim step) (0, 0)) as [s1 l1].
    destruct (nth i2 (trn_peel_tiles dim step) (0, 0)) as [s2 l2].
    lia.
  - assert (Hgt : i2 < i1) by lia.
    pose proof (trn_peel_tiles_ordered dim step i2 i1 Hstep Hgt H1) as Hord.
    destruct (nth i1 (trn_peel_tiles dim step) (0, 0)) as [s1 l1].
    destruct (nth i2 (trn_peel_tiles dim step) (0, 0)) as [s2 l2].
    lia.
Qed.

(** ** [memset(0.0)] zero-padding NaN-hygiene *)

Definition trn_zero_pad (k_active : nat) (f : nat -> Z) (k : nat) : Z :=
  if Nat.ltb k k_active then f k else 0%Z.

Local Lemma fold_right_Zadd_app : forall l1 l2,
  (fold_right Z.add 0 (l1 ++ l2) = fold_right Z.add 0 l1 + fold_right Z.add 0 l2)%Z.
Proof.
  induction l1 as [|a l1 IH]; intros l2; cbn; [lia|rewrite IH; lia].
Qed.

Local Lemma fold_right_Zadd_zeros : forall l,
  Forall (fun v => v = 0%Z) l ->
  fold_right Z.add 0%Z l = 0%Z.
Proof.
  induction l as [|a l IH]; intros Hall; cbn; [reflexivity|].
  inversion Hall; subst. rewrite IH; [lia|assumption].
Qed.

Theorem trn_zero_padded_dot_eq_exact : forall k_active k_pad a_stat b_mov m n,
  k_active <= k_pad ->
  trn_systolic_dot k_pad
    (fun k m' => trn_zero_pad k_active (fun k' => a_stat k' m') k)
    b_mov m n =
  trn_systolic_dot k_active a_stat b_mov m n.
Proof.
  intros k_active k_pad a_stat b_mov m n Hle.
  unfold trn_systolic_dot.
  replace k_pad with (k_active + (k_pad - k_active)) by lia.
  rewrite seq_app, map_app, fold_right_Zadd_app.
  replace (map (fun k => (trn_zero_pad k_active (fun k' => a_stat k' m) k * b_mov k n)%Z) (seq 0 k_active))
    with (map (fun k => (a_stat k m * b_mov k n)%Z) (seq 0 k_active)).
  - assert (Hz :
      fold_right Z.add 0%Z
        (map (fun k => (trn_zero_pad k_active (fun k' => a_stat k' m) k * b_mov k n)%Z)
             (seq (0 + k_active) (k_pad - k_active))) = 0%Z).
    { apply fold_right_Zadd_zeros, Forall_map, Forall_forall.
      intros k Hk. apply in_seq in Hk. unfold trn_zero_pad.
      destruct (Nat.ltb_spec k k_active); [lia|apply Z.mul_0_l]. }
    rewrite Hz. apply Z.add_0_r.
  - apply map_ext_in. intros k Hk. apply in_seq in Hk.
    unfold trn_zero_pad. destruct (Nat.ltb_spec k k_active); [reflexivity|lia].
Qed.

(** ** Negative control: untransposed stationary tile disagrees with logical dot *)

Theorem neg_untransposed_stationary_mismatch :
  let A := fun m k => if Nat.eqb m 0 && Nat.eqb k 1 then 1%Z else 0%Z in
  let B := fun k n => if Nat.eqb k 1 && Nat.eqb n 0 then 1%Z else 0%Z in
  trn_systolic_dot 2 A B 0 0 <> trn_logical_dot 2 A B 0 0.
Proof.
  vm_compute. discriminate.
Qed.

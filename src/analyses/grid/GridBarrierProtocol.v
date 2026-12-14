(** * The grid-barrier term is a grid barrier (#1705)

    [grid_barrier_term] (spec/target/GridBarrierTerm.v) is the instruction list that emit/GridBarrierPrinter.v
    prints. This file runs it on a small interleaving machine and proves, for [n < 2^31] blocks of [T] threads and
    a counter that is 0 at launch:
    - [grid_barrier_term_safe]: no thread leaves round [g] before every thread of every block has entered it. This
      is the condition under which the reference machine takes [ReleaseGrid] ([release_grid_all_waiting]);
    - [grid_barrier_term_completes]: when every block is resident ([grid_co_resident]), the round can always
      complete; [grid_barrier_term_needs_co_residency]: when a block never runs, no thread leaves round 1.

    What this does not prove. The machine makes the counter atomics sequentially consistent, and it has no other
    memory. So nothing here derives the release and acquire ordering of the kernel's own loads and stores, or that
    the GPU runs the printed PTX as this machine does: both stay in the hardware premise
    [grid_barrier_conformance]. The code between rounds is abstract: no other instruction writes the counter, and
    no block barrier of the kernel pairs with a [bar.sync 0] of the term. The block release rule is justified by
    [bar_sync_releases_block]. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.target Require Import Launch GridBarrier GridBarrierTerm.
From Kcert.Spec.machine Require Import Interleaving.
From Kcert.Spec.problem Require Import GridSourceRefinement.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** Semantics *)
Definition gb_word_eqb (a b : gb_word) : bool := match a, b with
  | GbThread, GbThread | GbBlock, GbBlock | GbBlocks, GbBlocks | GbIncrement, GbIncrement | GbOld, GbOld
  | GbCurrent, GbCurrent => true | _, _ => false end.
Definition gb_pred_eqb (a b : gb_pred) : bool := match a, b with GbSkip, GbSkip | GbTest, GbTest => true | _, _ => false end.
Definition gb_label_eqb (a b : gb_label) : bool := match a, b with GbWait, GbWait | GbDone, GbDone => true | _, _ => false end.

(** [gb_round]: the rounds the thread has entered. A thread whose [gb_pc] is the program's length is outside. *)
Record gb_thread := mk_gb_thread { gb_pc : nat; gb_words : gb_word -> Z; gb_preds : gb_pred -> bool; gb_round : nat }.
Record gb_state := mk_gb_state { gb_counter : Z; gb_threads : nat -> nat -> gb_thread }.

Fixpoint gb_target (l : gb_label) (program : list gb_line) : option nat := match program with
  | [] => None
  | (Some l', _) :: rest => if gb_label_eqb l l' then Some 0 else option_map S (gb_target l rest)
  | (None, _) :: rest => option_map S (gb_target l rest) end.
Definition gb_set_word (x : gb_thread) d v :=
  mk_gb_thread (S (gb_pc x)) (fun r => if gb_word_eqb r d then v else gb_words x r) (gb_preds x) (gb_round x).
Definition gb_set_pred (x : gb_thread) p v :=
  mk_gb_thread (S (gb_pc x)) (gb_words x) (fun q => if gb_pred_eqb q p then v else gb_preds x q) (gb_round x).
Definition gb_jump (x : gb_thread) pc := mk_gb_thread pc (gb_words x) (gb_preds x) (gb_round x).
Definition gb_enter (x : gb_thread) := mk_gb_thread 0 (gb_words x) (gb_preds x) (S (gb_round x)).

(** One instruction of thread [t] of block [b], other than [bar.sync]. *)
Definition gb_execute program (n b t : nat) (c : Z) (x : gb_thread) : option (Z * gb_thread) :=
  match nth_error program (gb_pc x) with
  | None | Some (_, GbBarSync _) => None
  | Some (_, GbMov d s) =>
      Some (c, gb_set_word x d (Z.of_nat match s with GbTidX => t | GbCtaidX => b | GbNctaidX => n end))
  | Some (_, GbSetpNe p a z) => Some (c, gb_set_pred x p (negb (Z.eqb (gb_words x a) z)))
  | Some (_, GbSetpEq p a z) => Some (c, gb_set_pred x p (Z.eqb (gb_words x a) z))
  | Some (_, GbBraIf p l) => if gb_preds x p then option_map (fun pc => (c, gb_jump x pc)) (gb_target l program)
      else Some (c, gb_jump x (S (gb_pc x)))
  | Some (_, GbSubFrom d z a) => Some (c, gb_set_word x d ((z - gb_words x a) mod grid_modulus)%Z)
  | Some (_, GbSelect d a z p) => Some (c, gb_set_word x d (if gb_preds x p then gb_words x a else z))
  | Some (_, GbAtomAddRelease d a) => Some (((c + gb_words x a) mod grid_modulus)%Z, gb_set_word x d c)
  | Some (_, GbLoadAcquire d) => Some (c, gb_set_word x d c)
  | Some (_, GbXor d a a') => Some (c, gb_set_word x d (Z.lxor (gb_words x a) (gb_words x a')))
  | Some (_, GbAnd d a z) => Some (c, gb_set_word x d (Z.land (gb_words x a) z)) end.

Definition gb_update (f : nat -> nat -> gb_thread) b t x : nat -> nat -> gb_thread :=
  fun b' t' => if Nat.eqb b' b && Nat.eqb t' t then x else f b' t'.
Definition gb_advance_block (f : nat -> nat -> gb_thread) b : nat -> nat -> gb_thread :=
  fun b' t' => if Nat.eqb b' b then gb_jump (f b' t') (S (gb_pc (f b' t'))) else f b' t'.
Definition gb_at_bar (program : list gb_line) id (x : gb_thread) : Prop :=
  exists l, nth_error program (gb_pc x) = Some (l, GbBarSync id).

(** [n] blocks of [T] threads. Only resident blocks run. The counter accesses of all threads interleave, so they
    are sequentially consistent. [bar.sync id] releases a block when all its threads wait at [id], at any
    occurrence. *)
Inductive gb_step program (n T : nat) (resident : nat -> Prop) (s : gb_state) : gb_state -> Prop :=
| gb_step_enter b t : b < n -> t < T -> resident b -> gb_pc (gb_threads s b t) = length program ->
    gb_step program n T resident s
      (mk_gb_state (gb_counter s) (gb_update (gb_threads s) b t (gb_enter (gb_threads s b t))))
| gb_step_execute b t c x : b < n -> t < T -> resident b ->
    gb_execute program n b t (gb_counter s) (gb_threads s b t) = Some (c, x) ->
    gb_step program n T resident s (mk_gb_state c (gb_update (gb_threads s) b t x))
| gb_step_release b id : b < n -> resident b -> (forall t, t < T -> gb_at_bar program id (gb_threads s b t)) ->
    gb_step program n T resident s (mk_gb_state (gb_counter s) (gb_advance_block (gb_threads s) b)).
Inductive gb_run program n T resident (s : gb_state) : gb_state -> Prop :=
| gb_run_refl : gb_run program n T resident s s
| gb_run_step u v : gb_run program n T resident s u -> gb_step program n T resident u v -> gb_run program n T resident s v.

(** At launch the counter is [c], every thread is outside, and the registers hold anything. *)
Definition gb_launch (program : list gb_line) (c : Z) (s : gb_state) : Prop :=
  gb_counter s = c /\ forall b t, gb_pc (gb_threads s b t) = length program /\ gb_round (gb_threads s b t) = 0.
(** The thread has left round [g]. *)
Definition gb_left (program : list gb_line) (g : nat) (x : gb_thread) : Prop :=
  g < gb_round x \/ (g = gb_round x /\ gb_pc x = length program).

(** ** 32-bit facts *)
Lemma gb_bit31 : forall v, (0 <= v < grid_modulus)%Z -> Z.testbit v 31 = grid_generation v.
Proof.
  intros v H; unfold grid_generation; rewrite Z.mod_small by exact H.
  rewrite Z.testbit_odd, Z.shiftr_div_pow2 by lia. unfold grid_modulus, grid_half in *.
  destruct (Z.leb_spec (2 ^ 31) v).
  - replace (v / 2 ^ 31)%Z with 1%Z; [reflexivity|]. apply Z.div_unique with (v - 2 ^ 31)%Z; lia.
  - rewrite Z.div_small by lia. reflexivity.
Qed.
Lemma gb_mask : forall v, Z.eqb (Z.land v 0x80000000) 0 = negb (Z.testbit v 31).
Proof.
  intros v. change 0x80000000%Z with (2 ^ 31)%Z. destruct (Z.testbit v 31) eqn:E; cbn [negb].
  - apply Z.eqb_neq; intros H. apply (f_equal (fun z => Z.testbit z 31)) in H.
    rewrite Z.land_spec, E, Z.pow2_bits_true, Z.bits_0 in H by lia. discriminate.
  - apply Z.eqb_eq, Z.bits_inj'; intros k Hk. rewrite Z.land_spec, Z.bits_0, Z.pow2_bits_eqb by lia.
    destruct (Z.eqb_spec 31 k) as [<-|]; [rewrite E; reflexivity|apply andb_false_r].
Qed.

(** ** The invariant
    [R] rounds are complete and the blocks [A] have arrived in round [S R]. *)
Definition gb_base (R : nat) : Z := if Nat.odd R then grid_half else 0%Z.
Definition gb_leader_pre (n b : nat) (x : gb_thread) : Prop := match gb_pc x with
  | 1 | 4 => True
  | 2 => gb_words x GbThread = 0%Z
  | 3 => gb_preds x GbSkip = false
  | 5 => gb_words x GbBlock = Z.of_nat b
  | 6 => gb_words x GbBlock = Z.of_nat b /\ gb_words x GbBlocks = Z.of_nat n
  | 7 => gb_words x GbBlocks = Z.of_nat n /\ gb_preds x GbTest = Nat.eqb b 0
  | 8 => gb_words x GbIncrement = (grid_half + 1 - Z.of_nat n)%Z /\ gb_preds x GbTest = Nat.eqb b 0
  | 9 => gb_words x GbIncrement = grid_increment (Z.of_nat n) b
  | _ => False end.
(** [released]: the thread's round is complete. *)
Definition gb_leader_post (released : Prop) (x : gb_thread) : Prop :=
  let old := Z.testbit (gb_words x GbOld) 31 = negb (Nat.odd (gb_round x)) in match gb_pc x with
  | 10 => old
  | 11 => old /\ (Z.testbit (gb_words x GbCurrent) 31 = Nat.odd (gb_round x) -> released)
  | 12 => old /\ (Z.testbit (gb_words x GbCurrent) 31 = true -> released)
  | 13 => old /\ (Z.eqb (gb_words x GbCurrent) 0 = false -> released)
  | 14 => old /\ (gb_preds x GbTest = false -> released)
  | 15 => released
  | _ => False end.
Definition gb_follower (t : nat) (x : gb_thread) : Prop := match gb_pc x with
  | 1 | 15 => True
  | 2 => gb_words x GbThread = Z.of_nat t
  | 3 => gb_preds x GbSkip = true
  | _ => False end.

Inductive gb_block_inv (n T b R : nat) (arrived : Prop) (f : nat -> gb_thread) : Prop :=
| gb_outer : ~ arrived ->
    (forall t, t < T -> (gb_pc (f t) = 16 /\ gb_round (f t) = R) \/ (gb_pc (f t) = 0 /\ gb_round (f t) = S R)) ->
    gb_block_inv n T b R arrived f
| gb_inner r : (forall t, t < T -> gb_round (f t) = r /\ (t <> 0 -> gb_follower t (f t))) ->
    (~ arrived /\ r = S R /\ gb_leader_pre n b (f 0)) \/
    ((arrived /\ r = S R \/ ~ arrived /\ r = R) /\ gb_leader_post (r = R) (f 0)) ->
    gb_block_inv n T b R arrived f.
Record gb_inv (n T R : nat) (A : list nat) (s : gb_state) : Prop := {
  gb_inv_nodup : NoDup A;
  gb_inv_bound : forall b, In b A -> b < n;
  gb_inv_short : length A < n;
  gb_inv_counter : gb_counter s = (gb_base R + grid_arrivals_sum (Z.of_nat n) A)%Z;
  gb_inv_blocks : forall b, b < n -> gb_block_inv n T b R (In b A) (gb_threads s b) }.

Lemma gb_block_inv_ext : forall n T b R P Q f g, (P <-> Q) -> 0 < T -> (forall t, t < T -> f t = g t) ->
  gb_block_inv n T b R P f -> gb_block_inv n T b R Q g.
Proof.
  intros n T b R P Q f g E HT H [O X|r X L].
  - apply gb_outer; [tauto|]. intros t Ht; rewrite <- H by exact Ht; auto.
  - apply gb_inner with r; [intros t Ht; rewrite <- H by exact Ht; auto|]. rewrite <- H by exact HT. tauto.
Qed.
Lemma gb_sum_range : forall n A, 0 < n -> (Z.of_nat n < grid_half)%Z -> NoDup A -> (forall b, In b A -> b < n) ->
  length A < n -> (0 <= grid_arrivals_sum (Z.of_nat n) A < grid_half)%Z.
Proof.
  intros n A P S D B L. destruct (in_dec Nat.eq_dec 0 A) as [Z|Z].
  - rewrite (grid_arrivals_sum_with_zero _ _ D Z).
    assert (1 <= length A) by (destruct A; [destruct Z|cbn; lia]). lia.
  - rewrite (grid_arrivals_sum_without_zero _ _ Z). lia.
Qed.
Lemma gb_base_cases : forall R, (gb_base R = 0 \/ gb_base R = grid_half)%Z.
Proof. intros R; unfold gb_base; destruct (Nat.odd R); auto. Qed.
Lemma gb_base_generation : forall R, grid_generation (gb_base R) = Nat.odd R.
Proof. intros R; unfold gb_base; destruct (Nat.odd R); reflexivity. Qed.

Lemma gb_leader_post_mono : forall (P Q : Prop) x, (P -> Q) -> gb_leader_post P x -> gb_leader_post Q x.
Proof.
  intros P Q x H. unfold gb_leader_post. cbv zeta. generalize (gb_pc x). intros pc.
  do 16 (destruct pc as [|pc]; [tauto|]). tauto.
Qed.

Local Arguments Z.modulo : simpl never.
Local Arguments Z.sub : simpl never.
Local Arguments Z.add : simpl never.
Local Arguments Z.land : simpl never.
Local Arguments Z.lxor : simpl never.
Local Arguments Z.eqb : simpl never.
Local Arguments Z.testbit : simpl never.
Local Arguments Z.of_nat : simpl never.
Local Arguments grid_modulus : simpl never.
Local Arguments grid_half : simpl never.
(** The cases [pc = 0 .. k - 1] and [k <= pc]. *)
Ltac gb_cases pc k := lazymatch k with O => idtac | S ?j => destruct pc as [|pc]; [|gb_cases pc j] end.

Section Protocol.
Variables n T : nat.
Hypothesis Blocks : 0 < n /\ (Z.of_nat n < grid_half)%Z.
Hypothesis Threads : 0 < T.

Lemma gb_inv_bit : forall R A s, gb_inv n T R A s ->
  (0 <= gb_counter s < grid_modulus)%Z /\ Z.testbit (gb_counter s) 31 = Nat.odd R.
Proof.
  intros R A s I. pose proof (gb_sum_range n A (proj1 Blocks) (proj2 Blocks) (gb_inv_nodup _ _ _ _ _ I)
    (gb_inv_bound _ _ _ _ _ I) (gb_inv_short _ _ _ _ _ I)) as Range.
  pose proof (gb_base_cases R) as Base.
  assert (C : (0 <= gb_counter s < grid_modulus)%Z).
  { rewrite (gb_inv_counter _ _ _ _ _ I). unfold grid_modulus, grid_half in *. lia. }
  split; [exact C|]. rewrite gb_bit31 by exact C. rewrite (gb_inv_counter _ _ _ _ _ I).
  rewrite (grid_generation_prefix n (gb_base R) A (proj1 Blocks) (proj2 Blocks) Base (gb_inv_nodup _ _ _ _ _ I)
    (gb_inv_bound _ _ _ _ _ I) (gb_inv_short _ _ _ _ _ I)). apply gb_base_generation.
Qed.

(** A step of one thread that keeps the counter keeps the invariant when it keeps the block's. *)
Lemma gb_inv_thread : forall R A s b t x, gb_inv n T R A s -> b < n ->
  gb_block_inv n T b R (In b A) (fun t' => if Nat.eqb t' t then x else gb_threads s b t') ->
  gb_inv n T R A (mk_gb_state (gb_counter s) (gb_update (gb_threads s) b t x)).
Proof.
  intros R A s b t x I Hb H. destruct I as [D B L C X]. constructor; cbn; auto.
  intros b' Hb'. unfold gb_update. destruct (Nat.eqb_spec b' b) as [->|Ne]; cbn [andb]; auto.
Qed.

Ltac gb_lia := unfold grid_modulus, grid_half in *; lia.

(** The atomic add of block [b]'s leader: the arrival of [b]. *)
Lemma gb_inv_arrive : forall R A s b x, gb_inv n T R A s -> b < n -> ~ In b A ->
  (forall t, t < T -> gb_round (gb_threads s b t) = S R /\ (t <> 0 -> gb_follower t (gb_threads s b t))) ->
  gb_round x = S R -> gb_leader_post False x ->
  exists R' A', gb_inv n T R' A' (mk_gb_state
    ((gb_counter s + grid_increment (Z.of_nat n) b) mod grid_modulus)%Z (gb_update (gb_threads s) b 0 x)).
Proof.
  intros R A s b x I Hb Out F Rx Px.
  assert (D : NoDup (b :: A)) by (constructor; [exact Out|apply I]).
  assert (B : forall b', In b' (b :: A) -> b' < n) by (intros b' [<-|H]; [exact Hb|exact (gb_inv_bound _ _ _ _ _ I b' H)]).
  assert (Sum : (gb_counter s + grid_increment (Z.of_nat n) b =
    gb_base R + grid_arrivals_sum (Z.of_nat n) (b :: A))%Z).
  { rewrite (gb_inv_counter _ _ _ _ _ I).
    change (grid_arrivals_sum (Z.of_nat n) (b :: A)) with (grid_increment (Z.of_nat n) b + grid_arrivals_sum (Z.of_nat n) A)%Z. lia. }
  assert (Block : forall R' (P : Prop), (P /\ S R = S R' \/ ~ P /\ S R = R') ->
    gb_block_inv n T b R' P (gb_update (gb_threads s) b 0 x b)).
  { intros R' P HP. apply gb_inner with (S R); unfold gb_update; rewrite Nat.eqb_refl; cbn [andb].
    - intros t Ht. destruct (Nat.eqb_spec t 0) as [->|Ne]; [split; [exact Rx|congruence]|auto].
    - cbn. right. split; [exact HP|exact (gb_leader_post_mono _ _ x (False_ind _) Px)]. }
  pose proof (grid_arrivals_length n _ D B) as Len. rewrite Sum.
  destruct (Nat.eq_dec (length (b :: A)) n) as [Full|Short].
  - exists (S R), []. constructor; cbn [gb_counter gb_threads]; [constructor|intros ? []|apply Blocks| |].
    + rewrite (grid_round_sum n _ D B Full (proj1 Blocks)). cbn [grid_arrivals_sum fold_right]. unfold gb_base.
      rewrite Nat.odd_succ, <- Nat.negb_odd. destruct (Nat.odd R); reflexivity.
    + intros b' Hb'. destruct (Nat.eq_dec b' b) as [->|Ne]; [apply Block; right; split; [intros []|reflexivity]|].
      assert (In' : In b' A).
      { assert (Inc : incl (seq 0 n) (b :: A)).
        { apply NoDup_length_incl; [exact D|rewrite length_seq; lia|]. intros y Hy; apply in_seq; specialize (B y Hy); lia. }
        destruct (Inc b') as [E|E]; [apply in_seq; lia|congruence|exact E]. }
      unfold gb_update. apply Nat.eqb_neq in Ne. rewrite Ne; cbn [andb].
      destruct (gb_inv_blocks _ _ _ _ _ I b' Hb') as [O _|r X [[O _]|[[[_ ->]|[O _]] L]]]; try contradiction.
      apply gb_inner with (S R); [exact X|]. right. split; [right; split; [intros []|reflexivity]|].
      refine (gb_leader_post_mono _ _ _ _ L). reflexivity.
  - assert (Less : length (b :: A) < n) by lia. exists R, (b :: A).
    constructor; cbn [gb_counter gb_threads]; [exact D|exact B|exact Less| |].
    + pose proof (gb_sum_range n _ (proj1 Blocks) (proj2 Blocks) D B Less). pose proof (gb_base_cases R).
      apply Z.mod_small. gb_lia.
    + intros b' Hb'. destruct (Nat.eq_dec b' b) as [->|Ne]; [apply Block; left; split; [left|]; reflexivity|].
      apply gb_block_inv_ext with (In b' A) (gb_threads s b'); [cbn; intuition congruence|exact Threads| |apply I; exact Hb'].
      intros t _. unfold gb_update. apply Nat.eqb_neq in Ne. rewrite Ne. reflexivity.
Qed.

Lemma gb_inv_step : forall resident R A s s', gb_inv n T R A s -> gb_step grid_barrier_term n T resident s s' ->
  exists R' A', gb_inv n T R' A' s'.
Proof.
  intros resident R A s s' I Step. pose proof (gb_inv_bit R A s I) as [Range Bit].
  destruct Step as [b t Hb Ht _ Out|b t c x Hb Ht _ Run|b id Hb _ Bar];
    pose proof (gb_inv_blocks _ _ _ _ _ I b Hb) as Block.
  - (* enter *)
    exists R, A. apply gb_inv_thread; [exact I|exact Hb|]. change (length grid_barrier_term) with 16 in Out.
    destruct Block as [O X|r X L].
    + apply gb_outer; [exact O|]. intros t' Ht'. destruct (Nat.eqb_spec t' t) as [->|_]; [|auto].
      right. cbn. destruct (X t Ht) as [[_ ->]|[E _]]; [auto|congruence].
    + exfalso. destruct (Nat.eq_dec t 0) as [->|Ne].
      * unfold gb_leader_pre, gb_leader_post in L. rewrite Out in L. tauto.
      * pose proof (proj2 (X t Ht) Ne) as F. unfold gb_follower in F. rewrite Out in F. exact F.
  - (* execute *)
    destruct Block as [O X|r X L].
    { exfalso. unfold gb_execute in Run. destruct (X t Ht) as [[E _]|[E _]]; rewrite E in Run; discriminate. }
    destruct (Nat.eq_dec t 0) as [->|Ne].
    + destruct L as [[O [-> L]]|[Arr L]].
      * (* leader before its arrival *)
        pose proof (proj1 (X 0 Ht)) as Rnd.
        assert (Keep : forall y, gb_round y = S R -> gb_leader_pre n b y ->
          exists R' A', gb_inv n T R' A' (mk_gb_state (gb_counter s) (gb_update (gb_threads s) b 0 y))).
        { intros y Ry Py. exists R, A. apply gb_inv_thread; [exact I|exact Hb|]. apply gb_inner with (S R).
          - intros t' Ht'. destruct (Nat.eqb_spec t' 0) as [->|Ne]; [split; [exact Ry|congruence]|auto].
          - left; cbn; auto. }
        unfold gb_leader_pre in L. unfold gb_execute in Run.
        destruct (gb_threads s b 0) as [pc w p rd] eqn:Th; cbn [gb_pc gb_words gb_preds gb_round] in *.
        gb_cases pc 10; cbn in Run, L; try contradiction; try discriminate.
        -- injection Run as <- <-. apply Keep; [exact Rnd|reflexivity].
        -- injection Run as <- <-. apply Keep; [exact Rnd|]. cbn. rewrite L. reflexivity.
        -- rewrite L in Run. injection Run as <- <-. apply Keep; [exact Rnd|exact Logic.I].
        -- injection Run as <- <-. apply Keep; [exact Rnd|reflexivity].
        -- injection Run as <- <-. apply Keep; [exact Rnd|]. cbn. auto.
        -- injection Run as <- <-. apply Keep; [exact Rnd|]. cbn. destruct L as [-> ->]. split; [reflexivity|].
           destruct b; reflexivity.
        -- injection Run as <- <-. apply Keep; [exact Rnd|]. cbn. destruct L as [-> ->]. split; [|reflexivity].
           rewrite Z.mod_small; gb_lia.
        -- injection Run as <- <-. apply Keep; [exact Rnd|]. cbn. destruct L as [-> ->]. unfold grid_increment.
           destruct (Nat.eqb b 0); reflexivity.
        -- injection Run as <- <-. rewrite L. eapply gb_inv_arrive; eauto.
           cbn. rewrite Bit, Rnd, Nat.odd_succ, <- Nat.negb_odd, negb_involutive. reflexivity.
      * (* leader after its arrival *)
        pose proof (proj1 (X 0 Ht)) as Rnd.
        assert (Load : Z.testbit (gb_counter s) 31 = Nat.odd r -> r = R).
        { intros E. destruct Arr as [[_ ->]|[_ ->]]; [|reflexivity]. rewrite Bit, Nat.odd_succ, <- Nat.negb_odd in E.
          destruct (Nat.odd R); discriminate. }
        assert (Keep : forall y, gb_round y = r -> gb_leader_post (r = R) y ->
          exists R' A', gb_inv n T R' A' (mk_gb_state (gb_counter s) (gb_update (gb_threads s) b 0 y))).
        { intros y Ry Py. exists R, A. apply gb_inv_thread; [exact I|exact Hb|]. apply gb_inner with r.
          - intros t' Ht'. destruct (Nat.eqb_spec t' 0) as [->|Ne]; [split; [exact Ry|congruence]|auto].
          - right; cbn; auto. }
        unfold gb_leader_post in L. unfold gb_execute in Run.
        destruct (gb_threads s b 0) as [pc w p rd] eqn:Th; cbn [gb_pc gb_words gb_preds gb_round] in *.
        gb_cases pc 16; cbn in Run, L; try contradiction; try discriminate.
        -- injection Run as <- <-. apply Keep; [exact Rnd|]. cbn. rewrite Rnd in *. auto.
        -- injection Run as <- <-. apply Keep; [exact Rnd|]. cbn. destruct L as [Old Rel]. split; [exact Old|].
           rewrite Z.lxor_spec, Old. intros E. apply Rel. destruct (Z.testbit (w GbCurrent) 31), (Nat.odd rd); cbn in *; congruence.
        -- injection Run as <- <-. apply Keep; [exact Rnd|]. cbn -[Z.land Z.eqb]. destruct L as [Old Rel]. split; [exact Old|].
           rewrite gb_mask. intros E. apply Rel. destruct (Z.testbit (w GbCurrent) 31); [reflexivity|discriminate].
        -- injection Run as <- <-. apply Keep; [exact Rnd|]. cbn. exact L.
        -- destruct L as [Old Rel]. destruct (p GbTest); injection Run as <- <-; (apply Keep; [exact Rnd|]); cbn; auto.
    + (* another thread: to the second bar.sync *)
      pose proof (X t Ht) as [Rnd F]. specialize (F Ne).
      assert (Keep : forall y, gb_round y = r -> gb_follower t y ->
        exists R' A', gb_inv n T R' A' (mk_gb_state (gb_counter s) (gb_update (gb_threads s) b t y))).
      { intros y Ry Py. exists R, A. apply gb_inv_thread; [exact I|exact Hb|]. apply gb_inner with r.
        - intros t' Ht'. destruct (Nat.eqb_spec t' t) as [->|_]; auto.
        - destruct (Nat.eqb_spec 0 t); [congruence|exact L]. }
      unfold gb_follower in F. unfold gb_execute in Run.
      destruct (gb_threads s b t) as [pc w p rd] eqn:Th; cbn [gb_pc gb_words gb_preds gb_round] in *.
      gb_cases pc 16; cbn in Run, F; try contradiction; try discriminate.
      * injection Run as <- <-. apply Keep; [exact Rnd|reflexivity].
      * injection Run as <- <-. apply Keep; [exact Rnd|]. cbn. rewrite F. destruct t; [congruence|reflexivity].
      * rewrite F in Run. injection Run as <- <-. apply Keep; [exact Rnd|exact Logic.I].
  - (* bar.sync *)
    assert (Pc : forall t, t < T -> gb_pc (gb_threads s b t) = 0 \/ gb_pc (gb_threads s b t) = 15).
    { intros t Ht. destruct (Bar t Ht) as [l E]. revert E. generalize (gb_pc (gb_threads s b t)). intros pc E.
      do 16 (destruct pc as [|pc]; [cbn in E; try discriminate; auto|]). destruct pc; discriminate. }
    exists R, A. destruct I as [D B Len C X]. constructor; cbn; auto.
    intros b' Hb'. unfold gb_advance_block. destruct (Nat.eqb_spec b' b) as [->|_]; [|auto].
    destruct Block as [O Y|r Y L].
    + apply gb_inner with (S R).
      * intros t Ht. destruct (Pc t Ht) as [E|E], (Y t Ht) as [[E' _]|[E' Rnd]]; try congruence.
        cbn. rewrite Rnd, E. split; [reflexivity|intros _; exact Logic.I].
      * left. split; [exact O|]. split; [reflexivity|].
        destruct (Pc 0 Threads) as [E|E], (Y 0 Threads) as [[E' _]|[E' _]]; try congruence.
        rewrite E. exact Logic.I.
    + assert (Done : gb_pc (gb_threads s b 0) = 15 /\ ~ In b A /\ r = R).
      { unfold gb_leader_pre, gb_leader_post in L. destruct (Pc 0 Threads) as [E|E]; rewrite E in L; [tauto|].
        split; [exact E|]. destruct L as [[_ [_ []]]|[[[_ ->]|[O ->]] Rel]]; [lia|auto]. }
      destruct Done as [E0 [O ->]]. apply gb_outer; [exact O|]. intros t Ht. left. cbn.
      split; [|exact (proj1 (Y t Ht))]. destruct (Pc t Ht) as [E|E]; [|rewrite E; reflexivity].
      destruct (Nat.eq_dec t 0) as [->|Ne]; [congruence|].
      pose proof (proj2 (Y t Ht) Ne) as F. unfold gb_follower in F. rewrite E in F. destruct F.
Qed.

Lemma gb_inv_run : forall resident s s', gb_launch grid_barrier_term 0 s ->
  gb_run grid_barrier_term n T resident s s' -> exists R A, gb_inv n T R A s'.
Proof.
  intros resident s s' [C X] Run. induction Run as [|u v _ [R [A IH]] Step].
  - exists 0, []. constructor; [constructor|intros ? []|apply Blocks|exact C|].
    intros b _. apply gb_outer; [intros []|]. intros t _. left. exact (X b t).
  - exact (gb_inv_step resident R A u v IH Step).
Qed.

(** ** No thread leaves a round early *)
Theorem grid_barrier_term_safe : forall resident s s', gb_launch grid_barrier_term 0 s ->
  gb_run grid_barrier_term n T resident s s' ->
  forall g b t, b < n -> t < T -> gb_left grid_barrier_term g (gb_threads s' b t) ->
  forall b' t', b' < n -> t' < T -> g <= gb_round (gb_threads s' b' t').
Proof.
  intros resident s s' L Run g b t Hb Ht Left b' t' Hb' Ht'.
  destruct (gb_inv_run resident s s' L Run) as (R & A & I).
  assert (Complete : g <= R).
  { unfold gb_left in Left. change (length grid_barrier_term) with 16 in Left.
    destruct (gb_inv_blocks _ _ _ _ _ I b Hb) as [O X|r X Y].
    - destruct (X t Ht) as [[E E']|[E E']]; lia.
    - destruct (X t Ht) as [Rnd F]. assert (gb_pc (gb_threads s' b t) <> 16).
      { intros E. destruct (Nat.eq_dec t 0) as [->|Ne].
        - unfold gb_leader_pre, gb_leader_post in Y. rewrite E in Y. tauto.
        - specialize (F Ne). unfold gb_follower in F. rewrite E in F. exact F. }
      assert (r <= S R) by (destruct Y as [[_ [-> _]]|[[[_ ->]|[_ ->]] _]]; lia). lia. }
  destruct (gb_inv_blocks _ _ _ _ _ I b' Hb') as [O X|r X Y].
  - destruct (X t' Ht') as [[_ ->]|[_ ->]]; lia.
  - rewrite (proj1 (X t' Ht')). destruct Y as [[_ [-> _]]|[[[_ ->]|[_ ->]] _]]; lia.
Qed.

(** ** A co-resident launch can always complete the round *)
Lemma gb_run_trans : forall resident s u v, gb_run grid_barrier_term n T resident s u ->
  gb_run grid_barrier_term n T resident u v -> gb_run grid_barrier_term n T resident s v.
Proof. intros resident s u v H K. induction K; [exact H|eapply gb_run_step; eauto]. Qed.
Lemma gb_finite_choice : forall (P Q : nat -> Prop) k, (forall i, i < k -> P i \/ Q i) ->
  (exists i, i < k /\ P i) \/ (forall i, i < k -> Q i).
Proof.
  intros P Q k; induction k as [|k IH]; intros H; [right; lia|].
  destruct IH as [[i [Hi Pi]]|All]; [intros i Hi; apply H; lia|left; exists i; split; [lia|exact Pi]|].
  destruct (H k) as [Pk|Qk]; [lia|left; exists k; split; [lia|exact Pk]|].
  right. intros i Hi. destruct (Nat.eq_dec i k) as [->|]; [exact Qk|apply All; lia].
Qed.
Fixpoint gb_sum (f : nat -> nat) k : nat := match k with 0 => 0 | S k => f k + gb_sum f k end.
Lemma gb_sum_le : forall f g k, (forall i, i < k -> f i <= g i) -> gb_sum f k <= gb_sum g k.
Proof. intros f g k; induction k as [|k IH]; intros H; cbn; [lia|]. specialize (IH (fun i Hi => H i (Nat.lt_lt_succ_r _ _ Hi))). specialize (H k). lia. Qed.
Lemma gb_sum_lt : forall f g k j, (forall i, i < k -> f i <= g i) -> j < k -> f j < g j -> gb_sum f k < gb_sum g k.
Proof.
  intros f g k j; induction k as [|k IH]; intros H Hj L; [lia|]. cbn.
  pose proof (gb_sum_le f g k (fun i Hi => H i (Nat.lt_lt_succ_r _ _ Hi))).
  destruct (Nat.eq_dec j k) as [->|]; [lia|]. specialize (IH (fun i Hi => H i (Nat.lt_lt_succ_r _ _ Hi))). specialize (H k). lia.
Qed.

(** The work left before the thread is outside after round [G]. *)
Definition gb_rank (G : nat) (x : gb_thread) : nat := 13 * (G - gb_round x) +
  (if gb_pc x <=? 9 then 12 - gb_pc x else if gb_pc x <=? 14 then 2 else if gb_pc x =? 15 then 1 else 0).
Definition gb_work G (s : gb_state) : nat := gb_sum (fun b => gb_sum (fun t => gb_rank G (gb_threads s b t)) T) n.
Definition gb_below G (s : gb_state) : Prop := forall b t, b < n -> t < T -> gb_round (gb_threads s b t) <= G.
Definition gb_progress resident G s : Prop := exists s', gb_run grid_barrier_term n T resident s s' /\
  gb_below G s' /\ gb_work G s' < gb_work G s.

Lemma gb_progress_thread : forall resident G s s' b t x, gb_below G s -> b < n -> t < T ->
  gb_run grid_barrier_term n T resident s s' ->
  (forall b' t', gb_threads s' b' t' = gb_update (gb_threads s) b t x b' t') ->
  gb_round x <= G -> gb_rank G x < gb_rank G (gb_threads s b t) -> gb_progress resident G s.
Proof.
  intros resident G s s' b t x Below Hb Ht Run Same Rx Less. exists s'. split; [exact Run|].
  assert (Le : forall b' t', gb_rank G (gb_threads s' b' t') <= gb_rank G (gb_threads s b' t')).
  { intros b' t'. rewrite Same. unfold gb_update. destruct (Nat.eqb_spec b' b) as [->|]; cbn [andb]; [|lia].
    destruct (Nat.eqb_spec t' t) as [->|]; lia. }
  split.
  - intros b' t' Hb' Ht'. rewrite Same. unfold gb_update. destruct (_ && _); [exact Rx|auto].
  - apply gb_sum_lt with b; [intros; apply gb_sum_le; auto|exact Hb|].
    apply gb_sum_lt with t; [auto|exact Ht|]. rewrite Same. unfold gb_update. rewrite !Nat.eqb_refl. exact Less.
Qed.

(** Steps of one thread that keep the counter. *)
Inductive gb_local b t c : gb_thread -> gb_thread -> Prop :=
| gb_local_refl x : gb_local b t c x x
| gb_local_step x y z : gb_execute grid_barrier_term n b t c x = Some (c, y) -> gb_local b t c y z -> gb_local b t c x z.
Lemma gb_local_run : forall (resident : nat -> Prop) b t x y c, b < n -> t < T -> resident b -> gb_local b t c x y ->
  forall s, gb_counter s = c -> gb_threads s b t = x -> exists s', gb_run grid_barrier_term n T resident s s' /\
    forall b' t', gb_threads s' b' t' = gb_update (gb_threads s) b t y b' t'.
Proof.
  intros resident b t x y c Hb Ht Res Local. induction Local as [x|x y z Step _ IH]; intros s C X.
  - exists s. split; [apply gb_run_refl|]. intros b' t'. unfold gb_update.
    destruct (Nat.eqb_spec b' b) as [->|]; [|reflexivity]. destruct (Nat.eqb_spec t' t) as [->|]; [exact X|reflexivity].
  - rewrite <- C, <- X in Step.
    destruct (IH (mk_gb_state (gb_counter s) (gb_update (gb_threads s) b t y)) C) as [s' [Run Same]].
    { cbn. unfold gb_update. rewrite !Nat.eqb_refl. reflexivity. }
    exists s'. split.
    + refine (gb_run_trans _ _ _ _ (gb_run_step _ _ _ _ _ _ _ (gb_run_refl _ _ _ _ _) _) Run).
      apply gb_step_execute; assumption.
    + intros b' t'. rewrite Same. cbn. unfold gb_update. destruct (_ && _); reflexivity.
Qed.

Ltac gb_one := eapply gb_local_step; [reflexivity|].
(** After the release a spinning leader reaches the second [bar.sync]. *)
Lemma gb_leader_exits : forall b c x, Z.testbit c 31 = Nat.odd (gb_round x) ->
  Z.testbit (gb_words x GbOld) 31 = negb (Nat.odd (gb_round x)) -> 10 <= gb_pc x <= 14 ->
  exists y, gb_local b 0 c x y /\ gb_pc y = 15 /\ gb_round y = gb_round x.
Proof.
  intros b c.
  assert (L10 : forall w p r, Z.testbit c 31 = Nat.odd r -> Z.testbit (w GbOld) 31 = negb (Nat.odd r) ->
    exists y, gb_local b 0 c (mk_gb_thread 10 w p r) y /\ gb_pc y = 15 /\ gb_round y = r).
  { intros w p r C Old. eexists (gb_jump _ 15). split; [do 4 gb_one; eapply gb_local_step; [|apply gb_local_refl]|split; [reflexivity|]].
    - unfold gb_execute. cbn. rewrite gb_mask, Z.lxor_spec, C, Old. destruct (Nat.odd r); reflexivity.
    - reflexivity. }
  assert (L14 : forall w p r, Z.testbit c 31 = Nat.odd r -> Z.testbit (w GbOld) 31 = negb (Nat.odd r) ->
    exists y, gb_local b 0 c (mk_gb_thread 14 w p r) y /\ gb_pc y = 15 /\ gb_round y = r).
  { intros w p r C Old. destruct (p GbTest) eqn:E.
    - destruct (L10 w p r C Old) as [y [Run Y]]. exists y. split; [|exact Y].
      eapply gb_local_step; [|exact Run]. unfold gb_execute. cbn. rewrite E. reflexivity.
    - exists (mk_gb_thread 15 w p r). split; [|split; reflexivity].
      eapply gb_local_step; [|apply gb_local_refl]. unfold gb_execute. cbn. rewrite E. reflexivity. }
  intros [pc w p r] C Old Pc. cbn [gb_pc gb_words gb_round] in *.
  assert (pc = 10 \/ pc = 11 \/ pc = 12 \/ pc = 13 \/ pc = 14) as [->|[->|[->|[->| ->]]]] by lia.
  - apply L10; assumption.
  - edestruct L14 as [y [Run Y]]; [exact C| |exists y; split; [do 3 gb_one; exact Run|exact Y]]. exact Old.
  - edestruct L14 as [y [Run Y]]; [exact C| |exists y; split; [do 2 gb_one; exact Run|exact Y]]. exact Old.
  - edestruct L14 as [y [Run Y]]; [exact C| |exists y; split; [gb_one; exact Run|exact Y]]. exact Old.
  - apply L14; assumption.
Qed.

Lemma gb_progress_release : forall (resident : nat -> Prop) G s b, gb_below G s -> b < n -> resident b ->
  (forall t, t < T -> gb_pc (gb_threads s b t) = 0) \/ (forall t, t < T -> gb_pc (gb_threads s b t) = 15) ->
  gb_progress resident G s.
Proof.
  intros resident G s b Below Hb Res Pc.
  exists (mk_gb_state (gb_counter s) (gb_advance_block (gb_threads s) b)). split; [|split].
  - eapply gb_run_step; [apply gb_run_refl|]. apply gb_step_release with 0; [exact Hb|exact Res|].
    intros t Ht. unfold gb_at_bar. destruct Pc as [Pc|Pc]; rewrite (Pc t Ht); eexists; reflexivity.
  - intros b' t Hb' Ht. cbn. unfold gb_advance_block. destruct (Nat.eqb b' b); cbn; auto.
  - assert (Less : forall t, t < T -> gb_rank G (gb_jump (gb_threads s b t) (S (gb_pc (gb_threads s b t)))) < gb_rank G (gb_threads s b t)).
    { intros t Ht. unfold gb_rank. cbn [gb_jump gb_round gb_pc]. destruct Pc as [Pc|Pc]; rewrite (Pc t Ht); cbn -[Nat.mul]; lia. }
    apply gb_sum_lt with b; [|exact Hb|].
    + intros b' _. apply gb_sum_le. intros t Ht. cbn. unfold gb_advance_block.
      destruct (Nat.eqb_spec b' b) as [->|]; [apply Nat.lt_le_incl, Less, Ht|lia].
    + apply gb_sum_lt with 0; [|exact Threads|]; cbn; unfold gb_advance_block; rewrite Nat.eqb_refl;
        [intros t Ht; apply Nat.lt_le_incl|]; apply Less; assumption.
Qed.

(** One instruction before the arrival. *)
Lemma gb_progress_early : forall (resident : nat -> Prop) G s b t, gb_below G s -> b < n -> t < T -> resident b ->
  1 <= gb_pc (gb_threads s b t) <= 9 -> gb_progress resident G s.
Proof.
  intros resident G s b t Below Hb Ht Res Pc.
  assert (Step : exists c x, gb_execute grid_barrier_term n b t (gb_counter s) (gb_threads s b t) = Some (c, x) /\
    gb_round x = gb_round (gb_threads s b t) /\ gb_rank G x < gb_rank G (gb_threads s b t)).
  { unfold gb_execute, gb_rank. destruct (gb_threads s b t) as [pc w p r]. cbn [gb_pc gb_words gb_preds gb_round] in *.
    gb_cases pc 10; try lia; cbn -[Nat.mul]; try (destruct (p GbSkip); cbn -[Nat.mul]);
      (eexists; eexists; split; [reflexivity|]); cbn -[Nat.mul]; lia. }
  destruct Step as (c & x & Run & Rx & Less).
  eapply gb_progress_thread with (x := x); [exact Below|exact Hb|exact Ht| | |rewrite Rx; auto|exact Less].
  - eapply gb_run_step; [apply gb_run_refl|]. eapply gb_step_execute; eauto.
  - reflexivity.
Qed.

Lemma gb_progress_block : forall (resident : nat -> Prop) G R A s b, gb_inv n T R A s -> gb_below G s -> b < n -> resident b ->
  gb_progress resident G s \/
  ((R = G /\ forall t, t < T -> gb_pc (gb_threads s b t) = 16 /\ gb_round (gb_threads s b t) = G) \/ (R < G /\ In b A)).
Proof.
  intros resident G R A s b I Below Hb Res. pose proof (gb_inv_bit R A s I) as [_ Bit].
  destruct (gb_inv_blocks _ _ _ _ _ I b Hb) as [O X|r X L].
  - destruct (Nat.eq_dec R G) as [->|Ne].
    + right; left. split; [reflexivity|]. intros t Ht. specialize (Below b t Hb Ht). destruct (X t Ht) as [Y|[_ Y]]; [exact Y|lia].
    + left. assert (R < G) by (pose proof (Below b 0 Hb Threads); destruct (X 0 Threads) as [[_ Y]|[_ Y]]; lia).
      destruct (gb_finite_choice (fun t => gb_pc (gb_threads s b t) = 16 /\ gb_round (gb_threads s b t) = R)
        (fun t => gb_pc (gb_threads s b t) = 0) T) as [[t [Ht [E Rnd]]]|All].
      * intros t Ht. destruct (X t Ht) as [Y|[Y _]]; auto.
      * eapply gb_progress_thread with (x := gb_enter (gb_threads s b t)); [exact Below|exact Hb|exact Ht| | | |].
        -- eapply gb_run_step; [apply gb_run_refl|]. eapply gb_step_enter; eauto.
        -- reflexivity.
        -- cbn. lia.
        -- unfold gb_rank. cbn [gb_enter gb_round gb_pc]. rewrite E, Rnd. cbn -[Nat.mul]. lia.
      * apply gb_progress_release with b; auto.
  - destruct (gb_finite_choice (fun t => 1 <= gb_pc (gb_threads s b t) <= 9)
      (fun t => t <> 0 -> gb_pc (gb_threads s b t) = 15) T) as [[t [Ht Early]]|Wait].
    + intros t Ht. destruct (Nat.eq_dec t 0) as [->|Ne]; [right; congruence|].
      pose proof (proj2 (X t Ht) Ne) as F. unfold gb_follower in F. revert F. generalize (gb_pc (gb_threads s b t)). intros pc F.
      do 16 (destruct pc as [|pc]; [first [destruct F; fail|left; lia|right; reflexivity]|]). destruct F.
    + left. eapply gb_progress_early; eauto.
    + destruct L as [[_ [_ L]]|[Arr L]].
      * left. apply gb_progress_early with b 0; auto. unfold gb_leader_pre in L. revert L. generalize (gb_pc (gb_threads s b 0)).
        intros pc L. do 10 (destruct pc as [|pc]; [first [destruct L; fail|lia]|]). destruct L.
      * assert (Pc : 10 <= gb_pc (gb_threads s b 0) <= 14 /\ Z.testbit (gb_words (gb_threads s b 0) GbOld) 31 =
          negb (Nat.odd (gb_round (gb_threads s b 0))) \/ gb_pc (gb_threads s b 0) = 15).
        { unfold gb_leader_post in L. cbv zeta in L. revert L. generalize (gb_pc (gb_threads s b 0)). intros pc L.
          do 16 (destruct pc as [|pc]; [first [destruct L; fail|right; reflexivity|left; split; [lia|tauto]]|]). destruct L. }
        destruct Pc as [[Pc Old]|Pc].
        -- destruct Arr as [[In' ->]|[_ ->]].
           ++ right; right. split; [|exact In']. pose proof (Below b 0 Hb Threads). rewrite (proj1 (X 0 Threads)) in H. lia.
           ++ left. pose proof (proj1 (X 0 Threads)) as Rnd.
              destruct (gb_leader_exits b (gb_counter s) (gb_threads s b 0)) as [y [Run [Py Ry]]]; [rewrite Rnd; exact Bit|exact Old|exact Pc|].
              destruct (gb_local_run resident b 0 _ y _ Hb Threads Res Run s eq_refl eq_refl) as [s' [Run' Same]].
              eapply gb_progress_thread; [exact Below|exact Hb|exact Threads|exact Run'|exact Same|rewrite Ry; auto|].
              unfold gb_rank. rewrite Py, Ry. destruct (Nat.leb_spec (gb_pc (gb_threads s b 0)) 9); [lia|].
              destruct (Nat.leb_spec (gb_pc (gb_threads s b 0)) 14); [cbn -[Nat.mul]; lia|lia].
        -- left. apply gb_progress_release with b; auto. right. intros t Ht. destruct (Nat.eq_dec t 0) as [->|]; auto.
Qed.

(** Co-residency: every block of the grid runs. *)
Definition grid_co_resident (resident : nat -> Prop) : Prop := forall b, b < n -> resident b.

Lemma gb_completes : forall resident G, grid_co_resident resident -> forall w s, gb_work G s <= w ->
  (exists R A, gb_inv n T R A s) -> gb_below G s -> exists s', gb_run grid_barrier_term n T resident s s' /\
    forall b t, b < n -> t < T -> gb_pc (gb_threads s' b t) = 16 /\ gb_round (gb_threads s' b t) = G.
Proof.
  intros resident G Res w; induction w as [w IH] using lt_wf_ind; intros s W [R [A I]] Below.
  destruct (gb_finite_choice (fun _ => gb_progress resident G s) (fun b =>
    (R = G /\ forall t, t < T -> gb_pc (gb_threads s b t) = 16 /\ gb_round (gb_threads s b t) = G) \/ (R < G /\ In b A)) n)
    as [[_ [_ (u & Run & Below' & Less)]]|All].
  - intros b Hb. eapply gb_progress_block; eauto.
  - destruct (IH (gb_work G u)) with (s := u) as [s' [Run' Done]]; [lia|lia| |exact Below'|].
    + clear - Run I Blocks Threads. induction Run as [|u v _ IHr Step]; [eauto|]. destruct IHr as [R' [A' I']]. exact (gb_inv_step resident R' A' u v I' Step).
    + exists s'. split; [exact (gb_run_trans _ _ _ _ Run Run')|exact Done].
  - exists s. split; [apply gb_run_refl|]. intros b t Hb Ht. destruct (All b Hb) as [[_ H]|[Lt _]]; [auto|exfalso].
    assert (Inc : incl (seq 0 n) A).
    { intros y Hy. apply in_seq in Hy. destruct (All y) as [[E _]|[_ H]]; [lia|lia|exact H]. }
    pose proof (NoDup_incl_length (seq_NoDup n 0) Inc) as Len. rewrite length_seq in Len.
    pose proof (gb_inv_short _ _ _ _ _ I). lia.
Qed.

(** From every reachable state of a co-resident launch, some continuation takes every thread out of one further
    round [G], which no thread has passed. This is freedom from deadlock, not fairness of the device's scheduler. *)
Theorem grid_barrier_term_completes : forall resident s s', grid_co_resident resident -> gb_launch grid_barrier_term 0 s ->
  gb_run grid_barrier_term n T resident s s' ->
  exists G s'', gb_run grid_barrier_term n T resident s' s'' /\ forall b t, b < n -> t < T ->
    gb_round (gb_threads s' b t) <= G /\ ~ gb_left grid_barrier_term G (gb_threads s' b t) /\
    gb_round (gb_threads s'' b t) = G /\ gb_left grid_barrier_term G (gb_threads s'' b t).
Proof.
  intros resident s s' Res L Run. destruct (gb_inv_run resident s s' L Run) as (R & A & I).
  assert (Below : forall b t, b < n -> t < T -> gb_round (gb_threads s' b t) <= S R /\
    ~ gb_left grid_barrier_term (S R) (gb_threads s' b t)).
  { intros b t Hb Ht. unfold gb_left. change (length grid_barrier_term) with 16.
    destruct (gb_inv_blocks _ _ _ _ _ I b Hb) as [O X|r X Y].
    - destruct (X t Ht) as [[E E']|[E E']]; lia.
    - destruct (X t Ht) as [Rnd F]. assert (gb_pc (gb_threads s' b t) <> 16).
      { intros E. destruct (Nat.eq_dec t 0) as [->|Ne].
        - unfold gb_leader_pre, gb_leader_post in Y. rewrite E in Y. tauto.
        - specialize (F Ne). unfold gb_follower in F. rewrite E in F. exact F. }
      assert (r <= S R) by (destruct Y as [[_ [-> _]]|[[[_ ->]|[_ ->]] _]]; lia). lia. }
  destruct (gb_completes resident (S R) Res _ s' (Nat.le_refl _)) as [s'' [Run' Done]];
    [eauto|intros b t Hb Ht; apply Below; assumption|].
  exists (S R), s''. split; [exact Run'|]. intros b t Hb Ht. destruct (Below b t Hb Ht), (Done b t Hb Ht) as [E E'].
  repeat split; auto. right. auto.
Qed.

(** Without co-residency nothing finishes: if one block never runs, no thread leaves the first round. *)
Theorem grid_barrier_term_needs_co_residency : forall (resident : nat -> Prop) s s' b', b' < n -> ~ resident b' ->
  gb_launch grid_barrier_term 0 s -> gb_run grid_barrier_term n T resident s s' ->
  forall b t, b < n -> t < T -> ~ gb_left grid_barrier_term 1 (gb_threads s' b t).
Proof.
  intros resident s s' b' Hb' Absent L Run b t Hb Ht Left.
  pose proof (grid_barrier_term_safe resident s s' L Run 1 b t Hb Ht Left b' 0 Hb' Threads) as Entered.
  assert (Same : gb_threads s' b' 0 = gb_threads s b' 0).
  { clear - Run Absent. induction Run as [|u v _ IH Step]; [reflexivity|]. rewrite <- IH.
    destruct Step as [b t _ _ Res|b t c x _ _ Res|b id _ Res]; cbn; unfold gb_update, gb_advance_block;
      (destruct (Nat.eqb_spec b' b) as [->|]; [contradiction|reflexivity]). }
  rewrite Same, (proj2 (proj2 L b' 0)) in Entered. lia.
Qed.
End Protocol.

(** ** The launch *)
(** The part of [grid_runtime_contract] that is arithmetic. [grid_counter_at_launch] is the value the runtime's
    memset writes; that it does is part of the contract, not checked here. *)
Definition grid_barrier_launch_checkb (l : grid_launch) : bool :=
  let grid := launch_grid (settings_shape (grid_launch_settings l)) in
  let block := launch_block (settings_shape (grid_launch_settings l)) in
  (dim_y grid =? 1)%Z && (dim_z grid =? 1)%Z &&
  (dim_y block =? 1)%Z && (dim_z block =? 1)%Z &&
  (1 <=? dim_x grid)%Z && (dim_x grid <? 2 ^ 31)%Z &&
  (grid_counter_at_launch l =? 0)%Z && (grid_counter_address l mod 128 =? 0)%Z.
Theorem grid_barrier_launch_checkb_contract : forall l init, grid_barrier_launch_checkb l = true ->
  (forall b, (0 <= b < grid_launch_blocks l)%Z -> In (Z.to_N b) (map participant_block (grid_launch_participants l))) ->
  grid_counter_separated l init -> grid_runtime_contract l init.
Proof.
  intros l init Check Full Separated. unfold grid_barrier_launch_checkb in Check.
  rewrite !andb_true_iff, !Z.eqb_eq, Z.leb_le, Z.ltb_lt in Check. destruct Check as [[[[[[[Y Z] BY] BZ] L] U] C] Al].
  constructor; auto.
Qed.

(** The theorems at a launch under the runtime contract, whose zeroed counter is the protocol's start. *)
Theorem grid_barrier_term_launch : forall l init T, grid_runtime_contract l init -> 0 < T ->
  let n := Z.to_nat (grid_launch_blocks l) in
  forall resident s s', gb_launch grid_barrier_term (grid_counter_at_launch l) s ->
  gb_run grid_barrier_term n T resident s s' ->
  (forall g b t, b < n -> t < T -> gb_left grid_barrier_term g (gb_threads s' b t) ->
     forall b' t', b' < n -> t' < T -> g <= gb_round (gb_threads s' b' t')) /\
  (grid_co_resident n resident -> exists G s'', gb_run grid_barrier_term n T resident s' s'' /\
     forall b t, b < n -> t < T ->
       gb_round (gb_threads s' b t) <= G /\ ~ gb_left grid_barrier_term G (gb_threads s' b t) /\
       gb_round (gb_threads s'' b t) = G /\ gb_left grid_barrier_term G (gb_threads s'' b t)).
Proof.
  intros l init T Contract Threads n resident s s' L Run.
  rewrite (Kcert.Spec.target.GridBarrier.contract_counter_zero _ _ Contract) in L.
  assert (Blocks : 0 < n /\ (Z.of_nat n < grid_half)%Z).
  { pose proof (Kcert.Spec.target.GridBarrier.contract_blocks _ _ Contract). unfold n, grid_half. lia. }
  split.
  - exact (grid_barrier_term_safe n T Blocks Threads resident s s' L Run).
  - intros Res. exact (grid_barrier_term_completes n T Blocks Threads resident s s' Res L Run).
Qed.

(** The term premise gives the approved one of every target, at the device of the term. *)
Theorem grid_barrier_term_premise : forall target device,
  grid_barrier_term_conformance device -> grid_premise target (device grid_barrier_term).
Proof. intros target device H. unfold grid_premise. match goal with |- if ?c then _ else _ => destruct c end; exact H. Qed.

(** Register pairs of a volumetric WGMMA consumer cover the compact
    phase words exactly. A pair is one aligned vector store. The two
    consumer groups have two 64-position accumulator tiles apiece. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import WgmmaTf32Contraction.
From Kcert.Analyses.numerics Require Import PhaseTailLayout.
From Kcert.Analyses.wgmma Require Import WgmmaLayout.

Open Scope nat_scope.

Definition l49_accumulator_register pair component := 2 * pair + component.
Definition l49_accumulator_position group half thread reg :=
  128 * group + 64 * half + wg_d_row thread reg.
Definition l49_tile_word group half thread reg :=
  l49_accumulator_position group half thread reg * 64 + wg_d_col thread reg.

Lemma l49_pair_shape : forall pair thread,
  let r0 := l49_accumulator_register pair 0 in
  let r1 := l49_accumulator_register pair 1 in
  wg_d_row thread r0 = wg_d_row thread r1 /\
  wg_d_col thread r1 = S (wg_d_col thread r0) /\
  wg_d_col thread r0 mod 2 = 0.
Proof.
  intros pair thread r0 r1.
  unfold r0, r1, l49_accumulator_register, wg_d_row, wg_d_col.
  repeat split; wg_nlia.
Qed.

Theorem l49_aligned_vector_store : forall group half thread pair,
  let r0 := l49_accumulator_register pair 0 in
  let r1 := l49_accumulator_register pair 1 in
  l49_tile_word group half thread r1 = S (l49_tile_word group half thread r0) /\
  (4 * l49_tile_word group half thread r0) mod 8 = 0.
Proof.
  intros group half thread pair r0 r1.
  pose proof (l49_pair_shape pair thread) as [R [C A]].
  cbv zeta in R, C, A. fold r0 r1 in R, C, A.
  unfold l49_tile_word, l49_accumulator_position.
  rewrite R, C. split; [lia|].
  pose proof (Nat.div_mod_eq (wg_d_col thread r0) 2) as Word.
  rewrite A in Word. wg_nlia.
Qed.

Theorem l49_tile_word_covered : forall position channel,
  position < 256 -> channel < 64 ->
  exists group half thread pair component,
    group < 2 /\ half < 2 /\ thread < 128 /\ pair < 16 /\ component < 2 /\
    l49_accumulator_position group half thread (l49_accumulator_register pair component) = position /\
    wg_d_col thread (l49_accumulator_register pair component) = channel.
Proof.
  intros position channel P C.
  pose proof (Nat.mod_upper_bound position 64 ltac:(lia)) as Row.
  destruct (wg_d_owned_once 64 ltac:(reflexivity) _ _ Row C)
    as [thread [reg [Thread [Reg [R [Column _]]]]]].
  change (reg < 32) in Reg.
  exists (position / 128), (position / 64 mod 2), thread, (reg / 2), (reg mod 2).
  unfold l49_accumulator_register, l49_accumulator_position.
  rewrite <- Nat.div_mod_eq. rewrite R, Column.
  repeat split; wg_nlia.
Qed.

Lemma l49_position_in_tile : forall group half thread reg,
  group < 2 -> half < 2 -> thread < 128 ->
  l49_accumulator_position group half thread reg < 256.
Proof.
  intros group half thread reg G H T.
  unfold l49_accumulator_position. pose proof (wg_d_row_bound thread reg T). lia.
Qed.

Theorem l49_tile_word_unique :
  forall group half thread reg other_group other_half other_thread other_reg,
  half < 2 -> other_half < 2 -> thread < 128 -> other_thread < 128 ->
  reg < 32 -> other_reg < 32 ->
  l49_tile_word group half thread reg = l49_tile_word other_group other_half other_thread other_reg ->
  group = other_group /\ half = other_half /\ thread = other_thread /\ reg = other_reg.
Proof.
  intros group half thread reg other_group other_half other_thread other_reg H H' T T' I I' Equal.
  destruct (wg_d_fragment_in_tile 64 ltac:(reflexivity) thread reg T I) as [Row Col].
  destruct (wg_d_fragment_in_tile 64 ltac:(reflexivity) other_thread other_reg T' I') as [Row' Col'].
  unfold l49_tile_word, l49_accumulator_position in Equal.
  destruct (pt_divmod ((group*2+half)*64 + wg_d_row thread reg) 64 (wg_d_col thread reg) Col) as [A C].
  destruct (pt_divmod ((other_group*2+other_half)*64 + wg_d_row other_thread other_reg)
    64 (wg_d_col other_thread other_reg) Col') as [A' C'].
  assert (Equal' : ((group*2+half)*64 + wg_d_row thread reg)*64 + wg_d_col thread reg =
    ((other_group*2+other_half)*64 + wg_d_row other_thread other_reg)*64 + wg_d_col other_thread other_reg).
  { repeat rewrite Nat.mul_add_distr_r. nia. }
  assert (Columns : wg_d_col thread reg = wg_d_col other_thread other_reg) by congruence.
  assert (Position : (group*2+half)*64 + wg_d_row thread reg =
                     (other_group*2+other_half)*64 + wg_d_row other_thread other_reg) by congruence.
  destruct (pt_divmod (group*2+half) 64 (wg_d_row thread reg) Row) as [GH Site].
  destruct (pt_divmod (other_group*2+other_half) 64 (wg_d_row other_thread other_reg) Row') as [GH' Site'].
  assert (Rows : wg_d_row thread reg = wg_d_row other_thread other_reg) by congruence.
  assert (Groups : group*2+half = other_group*2+other_half) by congruence.
  destruct (wg_d_fragment_injective _ _ _ _ T T' Rows Columns) as [Thread Register].
  repeat split; (assumption || lia).
Qed.

(** i2t is a 128-position group index. The emitter uses its group base
    before adding either accumulator half's coordinate. *)
Lemma l49_consumer_group_base :
  forall super_tile group half thread reg,
  ((2*super_tile+group)*128 + 64*half + wg_d_row thread reg)*64 + wg_d_col thread reg =
  256*super_tile*64 + l49_tile_word group half thread reg.
Proof.
  intros. unfold l49_tile_word, l49_accumulator_position. lia.
Qed.

Lemma l49_full_batch_vector_live :
  forall batch rows channel,
  (S batch)*64 <= rows -> S channel < 64 ->
  batch*64+channel < rows /\ batch*64+S channel < rows.
Proof. intros;lia. Qed.

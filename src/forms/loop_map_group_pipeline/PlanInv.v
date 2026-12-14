(** * The per-thread iteration invariant of phases A and B of the [loop.map_group_pipeline] kernel
    (#1639 step 3b, item (2); STATUS "Phase invariant (phase A/B agents)"). Shared by PlanIterA.v / PlanStep1.v
    (phase A, ph = 1) and the phase-B files (ph = 2).
    Thread (block b, lane l) runs its strided loop from the block's frozen memory [fz]; iteration [j] handles the
    column offset [o = l + j*T] of the group. [word o A c sA sc]: at column offset [o] the thread writes word [c]
    of allocation [A], whose bytes equal word [sc] of allocation [sA] of the serial memory [src]
    (phase A: global T cells (sA, sc) = (A, c) and their workgroup duplicates WT (sA, sc) = the T cell,
    src = serial_mid b; phase B: output cells, (sA, sc) = (A, c), src = serial_end b).
    [gp_phase_inv j m] after [j] iterations: headers as the initial memory; every byte outside the words of the
    done offsets keeps its [fz] value; every byte of a done word equals its serial source byte. *)
From Stdlib Require Import ZArith.ZArith Lia.
From Kcert.Spec.machine Require Import ByteMemory AddressBinding.
From Kcert.Analyses.phases Require Import PhaseRun.
Open Scope Z_scope.

Section Inv.
Variables (memory fz src:byte_memory) (T l:Z).
Variable word : Z -> nat -> Z -> nat -> Z -> Prop.   (* o A c sA sc *)

Definition gp_done (j:nat) (o:Z) : Prop := 0 <= o < l + Z.of_nat j * T /\ o mod T = l.

Definition gp_phase_inv (j:nat) (m:byte_memory) : Prop :=
  memory_headers_equal memory m /\
  (forall A off, (forall o c sA sc, gp_done j o -> word o A c sA sc -> ~ (4 * c <= off < 4 * c + 4)) ->
     phase_cell m A off = phase_cell fz A off) /\
  (forall o A c sA sc i, gp_done j o -> word o A c sA sc -> 0 <= i < 4 ->
     phase_cell m A (4 * c + i) = phase_cell src sA (4 * sc + i)).

Lemma gp_done_zero : forall o, 0 < T -> ~ gp_done 0 o.
Proof.
  intros o RT [[R0 R1] M]; cbn [Z.of_nat] in R1; rewrite Z.mul_0_l, Z.add_0_r in R1.
  pose proof (Z.mod_le o T R0 RT); lia.
Qed.

Lemma gp_phase_inv_zero : 0 < T -> memory_headers_equal memory fz -> gp_phase_inv 0 fz.
Proof.
  intros Rl H; split; [exact H|split].
  - reflexivity.
  - intros o A c sA sc i Dn; exfalso; exact (gp_done_zero o Rl Dn).
Qed.

(** ** One iteration: the done offsets grow by [l + j*T]. *)
Lemma gp_done_succ : forall j o, 0 < T -> 0 <= l < T ->
  gp_done (S j) o <-> gp_done j o \/ o = l + Z.of_nat j * T.
Proof.
  intros j o RT Rl; unfold gp_done; rewrite Nat2Z.inj_succ; split.
  - intros [[O0 O1] M].
    destruct (Z_lt_le_dec o (l + Z.of_nat j * T)) as [Lt|Ge]; [left; split; [lia|exact M]|right].
    pose proof (Z.div_mod o T ltac:(lia)) as Dm; rewrite M in Dm.
    set (q := o / T) in *.
    assert (Z.of_nat j <= q) by (clear - Dm Ge RT; nia).
    assert (q < Z.succ (Z.of_nat j)) by (clear - Dm O1 RT; nia).
    assert (q = Z.of_nat j) by lia; subst q; lia.
  - intros [[[O0 O1] M]| ->]; [split; [lia|exact M]|].
    split; [nia|].
    rewrite Z.mod_add by lia; apply Z.mod_small; lia.
Qed.

Lemma gp_cell_word : forall c c' i, 0 <= i < 4 -> 4 * c' <= 4 * c + i < 4 * c' + 4 -> c' = c.
Proof. intros; lia. Qed.

(** [word] names each cell at one offset only. *)
Hypothesis word_inj : forall o o' A c sA sc sA' sc', word o A c sA sc -> word o' A c sA' sc' -> o = o'.

Theorem gp_phase_inv_step : forall j m m', 0 < T -> 0 <= l < T -> gp_phase_inv j m ->
  memory_headers_equal memory m' ->
  (forall A off, (forall c sA sc, word (l + Z.of_nat j * T) A c sA sc -> ~ (4 * c <= off < 4 * c + 4)) ->
     phase_cell m' A off = phase_cell m A off) ->
  (forall A c sA sc i, word (l + Z.of_nat j * T) A c sA sc -> 0 <= i < 4 ->
     phase_cell m' A (4 * c + i) = phase_cell src sA (4 * sc + i)) ->
  gp_phase_inv (S j) m'.
Proof.
  intros j m m' RT Rl [_ [Frame Done]] H' Kept Wrote.
  set (oj := l + Z.of_nat j * T) in *.
  split; [exact H'|split].
  - intros A off Out.
    rewrite Kept.
    + apply Frame; intros o c sA sc Dn W; apply (Out o c sA sc); [apply gp_done_succ; auto|exact W].
    + intros c sA sc W; apply (Out oj c sA sc); [apply gp_done_succ; auto|exact W].
  - intros o A c sA sc i Dn W Ri.
    apply (gp_done_succ j o RT Rl) in Dn as [Dn| ->]; [|exact (Wrote A c sA sc i W Ri)].
    rewrite Kept; [exact (Done o A c sA sc i Dn W Ri)|].
    intros c' sA' sc' W' In'.
    pose proof (gp_cell_word c c' i Ri In') as ->.
    pose proof (word_inj _ _ _ _ _ _ _ _ W W') as Eo.
    destruct Dn as [[_ Lt] _]; unfold oj in Eo; lia.
Qed.
End Inv.

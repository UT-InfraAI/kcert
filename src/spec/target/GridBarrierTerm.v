(** * The grid barrier as a term (#1705)

    The grid barrier of [GridBarrier.v] is one fixed PTX sequence. This file gives it as a list of instructions,
    [grid_barrier_term], which emit/GridBarrierPrinter.v prints one instruction at a time. The counter is the only
    memory operand and the block count is read from [%nctaid.x], so neither is a parameter of the term. *)
From Stdlib Require Import ZArith.ZArith Lists.List Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Spec.target Require Import GridBarrier PtxBarSync.
Import ListNotations.
Local Open Scope nat_scope.

Inductive gb_word := GbThread | GbBlock | GbBlocks | GbIncrement | GbOld | GbCurrent.
Inductive gb_pred := GbSkip | GbTest.
Inductive gb_label := GbWait | GbDone.
(** [%tid.x], [%ctaid.x], [%nctaid.x]. *)
Inductive gb_special := GbTidX | GbCtaidX | GbNctaidX.

(** Words are 32-bit; the counter is the global word at the operand [$0]. *)
Inductive gb_instruction :=
| GbBarSync (id : nat)                                (* bar.sync id, over the whole block *)
| GbMov (d : gb_word) (s : gb_special)
| GbSetpNe (p : gb_pred) (a : gb_word) (imm : Z)
| GbSetpEq (p : gb_pred) (a : gb_word) (imm : Z)
| GbBraIf (p : gb_pred) (target : gb_label)
| GbSubFrom (d : gb_word) (imm : Z) (b : gb_word)     (* d = imm - b *)
| GbSelect (d a : gb_word) (imm : Z) (p : gb_pred)    (* d = p ? a : imm *)
| GbAtomAddRelease (d a : gb_word)                    (* d = counter; counter += a *)
| GbLoadAcquire (d : gb_word)
| GbXor (d a b : gb_word)
| GbAnd (d a : gb_word) (imm : Z).

Definition gb_line := (option gb_label * gb_instruction)%type.

Definition grid_barrier_term : list gb_line :=
  [(None, GbBarSync 0);
   (None, GbMov GbThread GbTidX);
   (None, GbSetpNe GbSkip GbThread 0);
   (None, GbBraIf GbSkip GbDone);
   (None, GbMov GbBlock GbCtaidX);
   (None, GbMov GbBlocks GbNctaidX);
   (None, GbSetpEq GbTest GbBlock 0);
   (None, GbSubFrom GbIncrement 0x80000001 GbBlocks);
   (None, GbSelect GbIncrement GbIncrement 1 GbTest);
   (None, GbAtomAddRelease GbOld GbIncrement);
   (Some GbWait, GbLoadAcquire GbCurrent);
   (None, GbXor GbCurrent GbCurrent GbOld);
   (None, GbAnd GbCurrent GbCurrent 0x80000000);
   (None, GbSetpEq GbTest GbCurrent 0);
   (None, GbBraIf GbTest GbWait);
   (Some GbDone, GbBarSync 0)].

(** ** Premises (#1705), APPROVED by the user 2026-12-08
    [device program l init final]: [device] of [GridBarrier.v] for a kernel whose grid barriers are each printed
    from [program]. The premise is the old one for the device at [grid_barrier_term]; it says nothing about any
    other program. The meaning of the PTX atomics, and their release and acquire ordering of other memory, stay
    part of it. *)
Definition grid_barrier_term_conformance
  (device : list gb_line -> grid_launch -> byte_memory -> byte_memory -> Prop) : Prop :=
  grid_barrier_conformance (device grid_barrier_term).

(** [bar.sync 0] without a count, in inline PTX, in a block of [T] threads: each of its generations [g] ([observed g])
    is one of barrier 0 with count [T], and only the block's threads arrive. *)
Definition bar_sync_counts_block (observed : bar_generation -> Prop) (T : nat) : Prop :=
  forall g, observed g -> bg_id g = 0 /\ bg_count g = T /\ forall t, In t (bg_arrived g) -> t < T.

(** With [ptx_bar_sync_warp_granular]: a released [bar.sync 0] had every thread of the block. *)
Theorem bar_sync_releases_block : forall device observed T, ptx_bar_sync_warp_granular device ->
  bar_sync_counts_block observed T -> 0 < T -> T mod 32 = 0 ->
  forall g, observed g -> bsd_releases device g -> forall t, t < T -> In t (bg_arrived g).
Proof.
  intros device observed T P1 Count Positive Warps g Seen Released t Ht.
  destruct (Count g Seen) as [Id [C Bound]].
  destruct (P1 g) as [Safe _]; [unfold bar_generation_admitted; rewrite Id, C; repeat split; [lia|assumption..]|].
  destruct (Safe Released) as [[Distinct [_ Len]] _].
  apply (NoDup_length_incl Distinct (l' := seq 0 T)).
  - rewrite length_seq; lia.
  - intros u Hu. apply in_seq. specialize (Bound u Hu). lia.
  - apply in_seq. lia.
Qed.

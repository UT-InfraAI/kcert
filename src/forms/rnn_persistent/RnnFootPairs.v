(** * Footprint disjointness of two threads of a phase launch (milestone 8, LSTM)

    [slots_local]: two different lanes of one block never make conflicting accesses in the same block phase:
    phase 0 writes [hs] words owned by (round, lane) ([hsi_owner]); phase 1 writes [part] words owned by
    (dot lane, row) ([pidx_owner]); phase 2 writes [act] at the lane's id; phase 3 writes [out] / [cn] / [hn]
    words owned by the cell lane ([outw_owner], [cidx_owner]); every other access of the phase is a read.

    [slots_cross]: lanes of two different blocks never conflict, in any pair of block phases: shared views are
    per block (different regions), the only global words written are [out] / [cn] / [hn] in phase 3, owned by
    (direction, unit, batch) and the units partition the hidden size across blocks; the only global words read
    that are also written are the previous [out] row ([out_read_write]: a different row) and the thread's own
    [cn] cell ([cidx_owner]).

    Region hypotheses: the views of a block lie in pairwise disjoint address ranges of their domains, the shared
    views of different blocks too ([Apart]); the global views are the same for every block ([Global]). *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext AccessEvents Ordering.
From Kcert.Analyses.phases Require Import WordMemory.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnIndex RnnEnv RnnSeg1 RnnPhaseLayout RnnPhaseThread RnnFootSlots.
Import ListNotations.
Open Scope Z_scope.

Definition shared_ids : list nat := [id_hs; id_part; id_act].
Definition global_ids : list nat := [id_whh; id_bhh; id_gx; id_h0; id_c0; id_out; id_cn; id_hn].

Section Pairs.
Variable dims : rnn_dims.
Hypothesis Ok : rnn_geometry_ok dims.
Variable dirs : nat.
Hypothesis Dirs : (dirs <= 2)%nat.
Local Notation H := (z (rd_hidden dims)).
Local Notation B := (z (rd_batch dims)).
Local Notation NT := (z (rd_threads dims)).
Local Notation HU := (z (rd_hidden dims / rd_units dims)).
Local Notation D := (z dirs).
Hypothesis OUTB : z (rd_out_b dims) = D * H.
Hypothesis OUTT : z (rd_out_t dims) = B * z (rd_out_b dims).
Variable G : nat.
Hypothesis HG : (G < rd_steps dims)%nat.
Variables (cfg : byte_memory_config) (limits : launch_limits).
Variables (ext : nat -> Z) (dom : Z -> nat -> memory_domain) (base : Z -> nat -> Z).
Hypothesis Apart : forall b1 b2 k1 k2 p1 p2, 0 <= b1 < D * HU -> 0 <= b2 < D * HU -> In k1 view_ids -> In k2 view_ids ->
  0 <= p1 < ext k1 -> 0 <= p2 < ext k2 -> (k1 <> k2 \/ (In k1 shared_ids /\ b1 <> b2)) -> dom b1 k1 = dom b2 k2 ->
  base b1 k1 + 4 * p1 + 4 <= base b2 k2 + 4 * p2 \/ base b2 k2 + 4 * p2 + 4 <= base b1 k1 + 4 * p1.
Hypothesis Global : forall b1 b2 k, 0 <= b1 < D * HU -> 0 <= b2 < D * HU -> In k global_ids ->
  dom b1 k = dom b2 k /\ base b1 k = base b2 k.

Variables (L1 L2 : launch_context) (d1 d2 : nat -> memref_descriptor).
Local Notation t1 := (gpu_identity_value L1 GpuThreadId AxisX).
Local Notation t2 := (gpu_identity_value L2 GpuThreadId AxisX).
Local Notation b1 := (gpu_identity_value L1 GpuBlockId AxisX).
Local Notation b2 := (gpu_identity_value L2 GpuBlockId AxisX).
Hypothesis T1 : 0 <= t1 < NT.
Hypothesis T2 : 0 <= t2 < NT.
Hypothesis K1 : 0 <= b1 < D * HU.
Hypothesis K2 : 0 <= b2 < D * HU.
Local Notation slot1 p e := (slot dims G cfg limits L1 d1 ext (dom b1) (base b1) p e).
Local Notation slot2 p e := (slot dims G cfg limits L2 d2 ext (dom b2) (base b2) p e).

Lemma views_split : forall k, In k view_ids -> In k shared_ids \/ In k global_ids.
Proof. intros k Hk; unfold view_ids, shared_ids, global_ids in *; cbn [In] in *; tauto. Qed.
Ltac nk := unfold id_whh, id_bhh, id_gx, id_h0, id_c0, id_out, id_cn, id_hn, id_hs, id_part, id_act in *; lia.

(** Two accesses to the same view of the same region and overlapping bytes are to the same word. *)
Lemma same_word : forall (b b' : Z) k pos pos', base b k = base b' k ->
  base b k + 4 * pos < base b' k + 4 * pos' + 4 -> base b' k + 4 * pos' < base b k + 4 * pos + 4 -> pos = pos'.
Proof. intros; lia. Qed.

Lemma conflict_word : forall o1 o2 m1 m2 a1 a2 k1 k2 pos1 pos2 v1 v2 bs1 bs2,
  byte_conflict (word_event o1 m1 a1 (dom b1 k1) (base b1 k1) pos1 v1 bs1) (word_event o2 m2 a2 (dom b2 k2) (base b2 k2) pos2 v2 bs2) ->
  dom b1 k1 = dom b2 k2 /\ base b1 k1 + 4 * pos1 < base b2 k2 + 4 * pos2 + 4 /\
  base b2 k2 + 4 * pos2 < base b1 k1 + 4 * pos1 + 4 /\ (m1 = WriteAccess \/ m2 = WriteAccess).
Proof.
  intros until bs2; intros [Dm [[Lo Hi] W]]; unfold event_end, event_address, word_event in Lo, Hi, Dm, W.
  cbn [event_domain event_base event_offset event_width event_mode storage_bytes Z.of_nat] in Dm, Lo, Hi, W.
  split; [exact Dm|split; [lia|split; [lia|exact W]]].
Qed.

Theorem slots_local : forall p a b, (p <= 3)%nat -> b1 = b2 -> t1 <> t2 -> slot1 p a -> slot2 p b -> ~ byte_conflict a b.
Proof.
  intros p a b Bound Eb Nt [k1 [pos1 [m1 [v1 [bs1 [-> [In1 [R1 [W1 Rd1]]]]]]]]] [k2 [pos2 [m2 [v2 [bs2 [-> [In2 [R2 [W2 Rd2]]]]]]]]] C.
  apply conflict_word in C as [Dm [Lo [Hi Wr]]].
  destruct (Nat.eq_dec k1 k2) as [<-|Nk];
    [|destruct (Apart b1 b2 k1 k2 pos1 pos2 K1 K2 In1 In2 R1 R2 (or_introl Nk) Dm); lia].
  rewrite <- Eb in Lo, Hi; pose proof (same_word b1 b1 k1 pos1 pos2 eq_refl Lo Hi) as <-.
  destruct p as [|[|[|[|p]]]]; [| | | |lia]; cbn [wslot rslot] in W1, W2, Rd1, Rd2;
    destruct m1, m2; destruct Wr as [Wr|Wr]; try discriminate.
  (* phase 0 *)
  - destruct (Rd1 eq_refl) as [X|[[X _]|[X _]]]; destruct (W2 eq_refl) as [_ [Y _]]; subst; try (cbn [In] in X); nk.
  - destruct (Rd2 eq_refl) as [X|[[X _]|[X _]]]; destruct (W1 eq_refl) as [_ [Y _]]; subst; try (cbn [In] in X); nk.
  - destruct (W1 eq_refl) as [_ [_ [r1 [l1 [_ [Hl1 [O1 E1]]]]]]]; destruct (W2 eq_refl) as [_ [_ [r2 [l2 [_ [Hl2 [O2 E2]]]]]]].
    rewrite E1 in E2; destruct (hsi_owner dims Ok dirs Dirs b1 K1 t1 t2 r1 r2 l1 l2 T1 T2 O1 O2 Hl1 Hl2 E2) as [Tt _]; contradiction.
  - destruct (W1 eq_refl) as [_ [_ [r1 [l1 [_ [Hl1 [O1 E1]]]]]]]; destruct (W2 eq_refl) as [_ [_ [r2 [l2 [_ [Hl2 [O2 E2]]]]]]].
    rewrite E1 in E2; destruct (hsi_owner dims Ok dirs Dirs b1 K1 t1 t2 r1 r2 l1 l2 T1 T2 O1 O2 Hl1 Hl2 E2) as [Tt _]; contradiction.
  (* phase 1 *)
  - pose proof (Rd1 eq_refl) as X; destruct (W2 eq_refl) as [_ [Y _]]; subst; nk.
  - pose proof (Rd2 eq_refl) as X; destruct (W1 eq_refl) as [_ [Y _]]; subst; nk.
  - destruct (W1 eq_refl) as [_ [_ [D1 [c1 [Hc1 E1]]]]]; destruct (W2 eq_refl) as [_ [_ [D2 [c2 [Hc2 E2]]]]].
    rewrite E1 in E2; destruct (pidx_owner dims Ok dirs Dirs b1 K1 t1 t2 c1 c2 T1 T2 D1 D2 Hc1 Hc2 E2) as [Tt _]; contradiction.
  - destruct (W1 eq_refl) as [_ [_ [D1 [c1 [Hc1 E1]]]]]; destruct (W2 eq_refl) as [_ [_ [D2 [c2 [Hc2 E2]]]]].
    rewrite E1 in E2; destruct (pidx_owner dims Ok dirs Dirs b1 K1 t1 t2 c1 c2 T1 T2 D1 D2 Hc1 Hc2 E2) as [Tt _]; contradiction.
  (* phase 2 *)
  - pose proof (Rd1 eq_refl) as X; destruct (W2 eq_refl) as [_ [Y _]]; subst; nk.
  - pose proof (Rd2 eq_refl) as X; destruct (W1 eq_refl) as [_ [Y _]]; subst; nk.
  - destruct (W1 eq_refl) as [_ [_ [_ E1]]]; destruct (W2 eq_refl) as [_ [_ [_ E2]]]; rewrite E1 in E2; contradiction.
  - destruct (W1 eq_refl) as [_ [_ [_ E1]]]; destruct (W2 eq_refl) as [_ [_ [_ E2]]]; rewrite E1 in E2; contradiction.
  (* phase 3 *)
  - destruct (Rd1 eq_refl) as [X|X]; destruct (W2 eq_refl) as [_ [_ [[Y _]|[[Y|Y] _]]]]; subst; nk.
  - destruct (Rd2 eq_refl) as [X|X]; destruct (W1 eq_refl) as [_ [_ [[Y _]|[[Y|Y] _]]]]; subst; nk.
  - destruct (W1 eq_refl) as [_ [P1 [[Ek1 E1]|[Ek1 E1]]]]; destruct (W2 eq_refl) as [_ [P2 [[Ek2 E2]|[Ek2 E2]]]];
      try (destruct Ek1 as [Ek1|Ek1]); try (destruct Ek2 as [Ek2|Ek2]); subst; try nk; rewrite <- Eb in *;
      first [destruct (outw_owner dims Ok dirs Dirs OUTB OUTT G HG t1 b1 t2 b1 T1 K1 T2 K1 P1 P2 E2); contradiction
            |destruct (cidx_owner dims Ok dirs Dirs G HG t1 b1 t2 b1 T1 K1 T2 K1 P1 P2 E2); contradiction].
  - destruct (W1 eq_refl) as [_ [P1 [[Ek1 E1]|[Ek1 E1]]]]; destruct (W2 eq_refl) as [_ [P2 [[Ek2 E2]|[Ek2 E2]]]];
      try (destruct Ek1 as [Ek1|Ek1]); try (destruct Ek2 as [Ek2|Ek2]); subst; try nk; rewrite <- Eb in *;
      first [destruct (outw_owner dims Ok dirs Dirs OUTB OUTT G HG t1 b1 t2 b1 T1 K1 T2 K1 P1 P2 E2); contradiction
            |destruct (cidx_owner dims Ok dirs Dirs G HG t1 b1 t2 b1 T1 K1 T2 K1 P1 P2 E2); contradiction].
Qed.

(** A global word written by a cell lane in phase 3 is accessed by no lane of another block. *)
Lemma cross_write : forall p k pos pos', (p <= 3)%nat -> b1 <> b2 -> In k global_ids ->
  wslot dims G L1 3 k pos ->
  (wslot dims G L2 p k pos' \/ rslot dims G L2 p k pos') -> pos = pos' -> False.
Proof.
  intros p k pos pos' Bound Nb Gk W1 Other <-; cbn [wslot] in W1; destruct W1 as [P1 [[-> E1]|[Ek E1]]].
  - destruct p as [|[|[|[|p]]]]; [| | | |lia]; cbn [wslot rslot] in Other;
      destruct Other as [W2|R2]; try (destruct W2 as [Y _]; nk); try (subst; nk);try (destruct R2 as [X|X];nk).
    + destruct R2 as [X|[[X _]|[_ [First [r [l [Hr [Hl [Okr E2]]]]]]]]]; [cbn [In] in X; nk|nk|].
      rewrite E1 in E2; exact (out_read_write dims Ok dirs Dirs OUTB OUTT G HG t2 b2 t1 b1 r l T2 K2 T1 K1 First Okr Hl P1 (eq_sym E2)).
    + destruct W2 as [P2 [[_ E2]|[Ek2 E2]]]; [|destruct Ek2 as [Ek2|Ek2]; nk].
      rewrite E1 in E2; destruct (outw_owner dims Ok dirs Dirs OUTB OUTT G HG t1 b1 t2 b2 T1 K1 T2 K2 P1 P2 E2); contradiction.
  - destruct p as [|[|[|[|p]]]]; [| | | |lia]; cbn [wslot rslot] in Other;
      destruct Other as [W2|R2]; try (destruct W2 as [Y _]; destruct Ek as [-> | ->]; nk);
      try (destruct Ek as [-> | ->]; subst; nk);try (destruct Ek as [-> | ->];destruct R2 as [X|X];nk).
    + destruct Ek as [-> | ->]; [|destruct R2 as [X|[[X _]|[X _]]]; [cbn [In] in X|..]; nk].
      destruct R2 as [X|[[_ [P2 [_ E2]]]|[X _]]]; [cbn [In] in X; nk| |nk].
      rewrite E1 in E2; destruct (cidx_owner dims Ok dirs Dirs G HG t1 b1 t2 b2 T1 K1 T2 K2 P1 P2 E2); contradiction.
    + destruct W2 as [P2 [[Ek2 _]|[Ek2 E2]]]; [destruct Ek as [-> | ->]; nk|].
      rewrite E1 in E2; destruct (cidx_owner dims Ok dirs Dirs G HG t1 b1 t2 b2 T1 K1 T2 K2 P1 P2 E2); contradiction.
Qed.
Lemma cross_write2 : forall p k pos pos', (p <= 3)%nat -> b2 <> b1 -> In k global_ids ->
  wslot dims G L2 3 k pos ->
  (wslot dims G L1 p k pos' \/ rslot dims G L1 p k pos') -> pos = pos' -> False.
Proof.
  intros p k pos pos' Bound Nb Gk W1 Other <-; cbn [wslot] in W1; destruct W1 as [P1 [[-> E1]|[Ek E1]]].
  - destruct p as [|[|[|[|p]]]]; [| | | |lia]; cbn [wslot rslot] in Other;
      destruct Other as [W2|R2]; try (destruct W2 as [Y _]; nk); try (subst; nk);try (destruct R2 as [X|X];nk).
    + destruct R2 as [X|[[X _]|[_ [First [r [l [Hr [Hl [Okr E2]]]]]]]]]; [cbn [In] in X; nk|nk|].
      rewrite E1 in E2; exact (out_read_write dims Ok dirs Dirs OUTB OUTT G HG t1 b1 t2 b2 r l T1 K1 T2 K2 First Okr Hl P1 (eq_sym E2)).
    + destruct W2 as [P2 [[_ E2]|[Ek2 E2]]]; [|destruct Ek2 as [Ek2|Ek2]; nk].
      rewrite E1 in E2; destruct (outw_owner dims Ok dirs Dirs OUTB OUTT G HG t2 b2 t1 b1 T2 K2 T1 K1 P1 P2 E2); contradiction.
  - destruct p as [|[|[|[|p]]]]; [| | | |lia]; cbn [wslot rslot] in Other;
      destruct Other as [W2|R2]; try (destruct W2 as [Y _]; destruct Ek as [-> | ->]; nk);
      try (destruct Ek as [-> | ->]; subst; nk);try (destruct Ek as [-> | ->];destruct R2 as [X|X];nk).
    + destruct Ek as [-> | ->]; [|destruct R2 as [X|[[X _]|[X _]]]; [cbn [In] in X|..]; nk].
      destruct R2 as [X|[[_ [P2 [_ E2]]]|[X _]]]; [cbn [In] in X; nk| |nk].
      rewrite E1 in E2; destruct (cidx_owner dims Ok dirs Dirs G HG t2 b2 t1 b1 T2 K2 T1 K1 P1 P2 E2); contradiction.
    + destruct W2 as [P2 [[Ek2 _]|[Ek2 E2]]]; [destruct Ek as [-> | ->]; nk|].
      rewrite E1 in E2; destruct (cidx_owner dims Ok dirs Dirs G HG t2 b2 t1 b1 T2 K2 T1 K1 P1 P2 E2); contradiction.
Qed.

Lemma write_global : forall L p k pos, (p <= 3)%nat -> In k global_ids -> wslot dims G L p k pos -> p = 3%nat.
Proof.
  intros L p k pos Bound Gk W; destruct p as [|[|[|[|p]]]]; [| | |reflexivity|lia]; cbn [wslot] in W;
    destruct W as [Y _]; subst; unfold global_ids in Gk; cbn [In] in Gk; nk.
Qed.

Theorem slots_cross : forall p1 p2 a b, (p1 <= 3)%nat -> (p2 <= 3)%nat -> b1 <> b2 -> slot1 p1 a -> slot2 p2 b ->
  ~ byte_conflict a b.
Proof.
  intros p1 p2 a b B1 B2 Nb [k1 [pos1 [m1 [v1 [bs1 [-> [In1 [R1 [W1 Rd1]]]]]]]]] [k2 [pos2 [m2 [v2 [bs2 [-> [In2 [R2 [W2 Rd2]]]]]]]]] C.
  apply conflict_word in C as [Dm [Lo [Hi Wr]]].
  destruct (Nat.eq_dec k1 k2) as [<-|Nk];
    [|destruct (Apart b1 b2 k1 k2 pos1 pos2 K1 K2 In1 In2 R1 R2 (or_introl Nk) Dm); lia].
  destruct (views_split k1 In1) as [Sh|Gl];
    [destruct (Apart b1 b2 k1 k1 pos1 pos2 K1 K2 In1 In2 R1 R2 (or_intror (conj Sh Nb)) Dm); lia|].
  destruct (Global b1 b2 k1 K1 K2 Gl) as [_ Eb]; rewrite Eb in Lo, Hi.
  pose proof (same_word b2 b2 k1 pos1 pos2 eq_refl Lo Hi) as Ep.
  destruct Wr as [Wr|Wr]; subst m1 || subst m2.
  - destruct (W1 eq_refl) as [_ W]; pose proof (write_global L1 p1 k1 pos1 B1 Gl W) as ->.
    apply (cross_write p2 k1 pos1 pos2 B2 Nb Gl W); [|exact Ep].
    destruct m2; [right; exact (Rd2 eq_refl)|left; exact (proj2 (W2 eq_refl))].
  - destruct (W2 eq_refl) as [_ W]; pose proof (write_global L2 p2 k1 pos2 B2 Gl W) as ->.
    apply (cross_write2 p1 k1 pos2 pos1 B1 (not_eq_sym Nb) Gl W); [|exact (eq_sym Ep)].
    destruct m1; [right; exact (Rd1 eq_refl)|left; exact (proj2 (W1 eq_refl))].
Qed.
End Pairs.

(** * The TMA box transaction-bytes premise (KCert #1649 PR C, P4; APPROVED 2026-12-07)

    The claim. A TMA tensor load in tile mode
    [cp.async.bulk.tensor.Nd.shared::cluster.global.tile.mbarrier::complete_tx::bytes [dst], [map, coords], [mbar]]
    (MLIR [nvvm.cp.async.bulk.tensor.shared.cluster.global]) whose tensor map has the box extents [box] (rank 1 to
    5, each extent in [[1, 256]]) and elements of [e] bytes ([e] in {1, 2, 4, 8}) completes, in total and
    in however many steps, exactly [e * prod box] transaction bytes on the mbarrier [mbar] of each destination CTA:
    the whole box, including the elements it fills because they are out of bounds. The staged printer carries that number as the
    load's [kcert.box_bytes] attribute; the premise is stated for loads whose attribute equals it
    ([tma_box_admitted]), so: a TMA load whose box has [kcert.box_bytes = b] completes exactly [b] transaction
    bytes on its mbarrier.

    It is the completion half of the im2col premise ([TmaIm2col.i2_completes]: an im2col load signals exactly its
    box of [128 * pixels] bytes) stated for tile-mode boxes; [tma_im2col_box_bytes] below shows an admitted im2col
    load's completion is of this form.

    The staged validator (analyses/staged/AsyncOpConsistency.v, [occ_okb]) checks that the byte count of every
    [mbarrier.arrive.expect_tx] is the sum of the [kcert.box_bytes] of the TMA loads issued on that mbarrier in the
    same loop body, and that the machine's token count is their number. Under the premise the mbarrier's
    transaction count then reaches zero exactly when every one of those loads has completed
    ([ptx_tma_expect_tx_completes]), which is what the machine's token counting ([ActMbarTmaComplete]) models;
    the consumer for an accepted program is analyses/staged/AsyncHardwarePremises.v.

    [device l tx] is the observation "a finished load of box [l] completed [tx] transaction bytes in total on its
    mbarrier". It is a parameter of the theorems that use the premise, never an axiom. The box sizes of the staged
    composites are placeholders (AsyncOpConsistency.v, [wgmma_box_a] / [wgmma_box_b]) until the printer derives
    them from the tensor maps.

    Status: APPROVED by the maintainer, 2026-12-07 (#1649). Validated by litmus on GH200 (600 random boxes of rank 1
    to 5, out-of-bounds boxes included, with controls of 16 bytes more and fewer). Record:
    docs/validation/async_ptx_premises. *)
From Stdlib Require Import ZArith.ZArith Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.target Require Import TmaIm2col.
Import ListNotations.
Local Open Scope nat_scope.

(** ** The box of a load *)
Record tma_box_load := mk_tma_box_load { tb_box : list nat; tb_elem_bytes : nat; tb_box_bytes : nat }.
Definition tma_box_full_bytes (l : tma_box_load) : nat := fold_right Nat.mul 1 (tb_box l) * tb_elem_bytes l.
Definition tma_box_admitted (l : tma_box_load) : Prop :=
  1 <= length (tb_box l) <= 5 /\ Forall (fun e => 1 <= e <= 256) (tb_box l) /\
  In (tb_elem_bytes l) [1; 2; 4; 8] /\ tb_box_bytes l = tma_box_full_bytes l.

(** ** The premise *)
Definition ptx_tma_box_bytes (device : tma_box_load -> nat -> Prop) : Prop :=
  forall l tx, tma_box_admitted l -> device l tx -> tx = tb_box_bytes l.
(** The h100@v0 instance: APPROVED 2026-12-07 (#1649). *)
Definition h100_ptx_tma_box_bytes (device : tma_box_load -> nat -> Prop) : Prop := ptx_tma_box_bytes device.

(** ** Facts of the model *)
Definition sum_box_bytes (ls : list tma_box_load) : nat := fold_right (fun l acc => tb_box_bytes l + acc) 0 ls.
Definition sum_nat (xs : list nat) : nat := fold_right Nat.add 0 xs.
(** The bytes completed so far: [done] marks which loads have completed. *)
Fixpoint done_bytes (done : list bool) (txs : list nat) : nat :=
  match done, txs with
  | d :: ds, t :: ts => (if d then t else 0) + done_bytes ds ts
  | _, _ => 0
  end.

Lemma admitted_box_bytes_pos : forall l, tma_box_admitted l -> 0 < tb_box_bytes l.
Proof.
  intros l (_ & Hbox & Helem & Hbytes). rewrite Hbytes. unfold tma_box_full_bytes.
  assert (0 < fold_right Nat.mul 1 (tb_box l)).
  { induction Hbox as [|e rest He _ IH]; cbn; [lia|]. apply Nat.mul_pos_pos; lia. }
  assert (0 < tb_elem_bytes l) by (cbn in Helem; lia). apply Nat.mul_pos_pos; assumption.
Qed.

Lemma done_bytes_le : forall ds txs, done_bytes ds txs <= sum_nat txs.
Proof.
  intros ds txs; revert ds; induction txs as [|t ts IH]; intros [|d ds]; cbn [done_bytes sum_nat fold_right]; try lia.
  specialize (IH ds). unfold sum_nat in IH. destruct d; lia.
Qed.

(** The loads on one mbarrier together complete the sum of their box bytes. *)
Theorem ptx_tma_box_bytes_sum : forall device, ptx_tma_box_bytes device ->
  forall loads txs, Forall tma_box_admitted loads -> Forall2 device loads txs -> sum_nat txs = sum_box_bytes loads.
Proof.
  intros device Premise loads txs Hadm Hdev. induction Hdev as [|l tx ls ts Hd Htail IH]; [reflexivity|].
  inversion Hadm as [|? ? Hl Hls]; subst. unfold sum_nat, sum_box_bytes in *. cbn [fold_right].
  rewrite (Premise l tx Hl Hd), (IH Hls). reflexivity.
Qed.

(** An [expect_tx] of the sum of the box bytes is met exactly when every load has completed. *)
Theorem ptx_tma_expect_tx_completes : forall device, ptx_tma_box_bytes device ->
  forall loads txs done, Forall tma_box_admitted loads -> Forall2 device loads txs -> length done = length loads ->
  (done_bytes done txs = sum_box_bytes loads <-> forallb (fun d => d) done = true).
Proof.
  intros device Premise loads txs done Hadm Hdev. revert done.
  induction Hdev as [|l tx ls ts Hd Htail IH]; intros done Hlen.
  - destruct done; [|discriminate]. cbn. tauto.
  - destruct done as [|d ds]; [discriminate|]. injection Hlen as Hlen.
    inversion Hadm as [|? ? Hl Hls]; subst. specialize (IH Hls ds Hlen).
    pose proof (admitted_box_bytes_pos l Hl) as Hpos.
    pose proof (done_bytes_le ds ts) as Le. rewrite (ptx_tma_box_bytes_sum device Premise ls ts Hls Htail) in Le.
    cbn [done_bytes forallb]. unfold sum_box_bytes in *. cbn [fold_right].
    rewrite (Premise l tx Hl Hd). destruct d; cbn [andb].
    + rewrite <- IH. lia.
    + split; [lia|discriminate].
Qed.

(** The im2col premise's completion is of this form: an admitted im2col load completes exactly the bytes of its
    box of [pixels] rows of 32 four-byte channels. *)
Definition im2col_box (m : im2col_map) : tma_box_load :=
  mk_tma_box_load [32; Z.to_nat (i2_pixels m)] 4 (Z.to_nat (i2_tx_bytes m)).
Theorem tma_im2col_box_bytes : forall device, tma_im2col_conformance device ->
  forall m l tx x image, i2_map_validb m = true -> i2_load_validb m l = true -> device m l tx x image ->
  tma_box_admitted (im2col_box m) /\ tx = Z.of_nat (tb_box_bytes (im2col_box m)).
Proof.
  intros device [Completes _] m l tx x image Hm Hl Hd.
  pose proof (Completes m l tx x image Hm Hl Hd) as Htx.
  unfold i2_map_validb in Hm. repeat rewrite andb_true_iff in Hm.
  destruct Hm as [[_ Hp0] Hp1]. apply Z.ltb_lt in Hp0. apply Z.leb_le in Hp1.
  unfold im2col_box, tma_box_admitted, tma_box_full_bytes, i2_tx_bytes in *. cbn [tb_box tb_elem_bytes tb_box_bytes].
  split; [|rewrite Htx; rewrite Z2Nat.id by lia; reflexivity].
  split; [cbn; lia|]. split; [constructor; [lia|constructor; [lia|constructor]]|]. split; [cbn; tauto|].
  cbn [fold_right]. rewrite Z2Nat.inj_mul by lia. change (Z.to_nat 128) with 128%nat. lia.
Qed.

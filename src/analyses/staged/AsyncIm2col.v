(** * The im2col TMA load in the epoch machine (KCert #1702)

    [NvvmTmaIm2colLoad] (analyses/staged/NvvmOps.v) adds no machine action: [im2col_lowers_as_tile] says it issues the
    same [ActMbarTmaIssue] as a tile-mode load, so slot ownership, the mbarrier's token count and the visibility after
    the wait are the rules already proved for tile mode. What differs is the box:

    - [async_im2col_box]: in a program the validator accepts, the load's printed [kcert.box_bytes] is 128 bytes per
      pixel, and that box is admitted ([tma_box_admitted]).
    - [tma_loads_mixed]: a device whose tile-mode loads satisfy P4 ([ptx_tma_box_bytes]) and whose im2col loads satisfy
      [tma_im2col_conformance] (rank 4) and [tma_im2col5_conformance] (rank 5) satisfies P4 on all of them, so
      [async_tma_expect_tx_completes] (AsyncHardwarePremises.v) holds for an mbarrier phase that mixes the three.

    Only the completion half of the im2col premises is used here. They do not say:
    - when, or in how many steps, the bytes arrive, or anything about two loads in flight at once;
    - that a wgmma (async proxy) may read the data: [i2_places] describes what a thread reads after its wait;
    - anything outside their class: FP32, SWIZZLE_128B, 32 channels per pixel, unit strides, at most 256 pixels,
      corners in [-16, 15] and offsets in [0, 15], a 1024-byte aligned destination, one destination CTA;
    - that the map a launch passes is the map of the premise, with the [pixels] the kernel prints.
    Both held on the GH200 for stride-1 maps; expecting 16 bytes too few traps (#1648,
    docs/validation/tma_im2col/). *)
From Stdlib Require Import Strings.String ZArith.ZArith Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import TmaIm2col TmaIm2col5 PtxTmaBoxBytes.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency.
Import ListNotations.
Local Open Scope nat_scope.

Theorem im2col_lowers_as_tile : forall cfg roles el it slot tmap mbar coords offsets pixels,
  lower_nvvm_op cfg roles el it (NvvmTmaIm2colLoad slot tmap mbar coords offsets pixels) =
  lower_nvvm_op cfg roles el it
    (NvvmCpAsyncBulkTensorLoad slot tmap mbar coords None (im2col_box_bytes pixels)).
Proof. reflexivity. Qed.

(** ** The box *)

Definition im2col_pixels_box (pixels : nat) : tma_box_load :=
  mk_tma_box_load [32; pixels] 4 (im2col_box_bytes pixels).

Lemma im2col_pixels_box_admitted : forall p, 1 <= p <= 256 -> tma_box_admitted (im2col_pixels_box p).
Proof.
  intros p Hp. unfold tma_box_admitted, tma_box_full_bytes, im2col_pixels_box, im2col_box_bytes.
  cbn [tb_box tb_elem_bytes tb_box_bytes]. split; [cbn; lia|].
  split; [constructor; [lia|constructor; [lia|constructor]]|]. split; [cbn; tauto|]. cbn [fold_right]. lia.
Qed.

Theorem async_im2col_box : forall rs threads uc prog slot tmap mbar coords offsets pixels ctx blk,
  async_cfg_consistent rs threads uc prog = true ->
  In (NvvmTmaIm2colLoad slot tmap mbar coords offsets pixels, ctx, blk) (prog_occs prog) ->
  tma_box_admitted (im2col_pixels_box pixels) /\
  tb_box_bytes (im2col_pixels_box pixels) =
    nvvm_op_tma_box_bytes (NvvmTmaIm2colLoad slot tmap mbar coords offsets pixels) /\
  ((List.length coords = 4 /\ List.length offsets = 2) \/ (List.length coords = 5 /\ List.length offsets = 3)).
Proof.
  intros rs threads uc prog slot tmap mbar coords offsets pixels ctx blk Hok Hin.
  unfold async_cfg_consistent in Hok. repeat (apply andb_prop in Hok as [Hok ?]).
  match goal with H : forallb (occ_okb rs) _ = true |- _ => rewrite forallb_forall in H; specialize (H _ Hin); rename H into Ho end.
  cbn [occ_okb] in Ho. apply andb_prop in Ho as [_ Ho]. unfold im2col_shape_okb in Ho.
  apply andb_prop in Ho as [Ho H256]. apply andb_prop in Ho as [Hr Hpos].
  apply Nat.ltb_lt in Hpos. apply Nat.leb_le in H256.
  split; [apply im2col_pixels_box_admitted; lia|]. split; [reflexivity|].
  apply orb_prop in Hr as [Hr|Hr]; apply andb_prop in Hr as [Hc Hf]; apply Nat.eqb_eq in Hc; apply Nat.eqb_eq in Hf; auto.
Qed.

(** A finished load of any of the three kinds, by the box it carries. *)
Definition mixed_tma_device (tile : tma_box_load -> nat -> Prop)
    (dev4 : im2col_map -> im2col_load -> Z -> (Z -> Z) -> (Z -> Z) -> Prop)
    (dev5 : im2col5_map -> im2col5_load -> Z -> (Z -> Z) -> (Z -> Z) -> Prop) (b : tma_box_load) (tx : nat) : Prop :=
  tile b tx \/
  (exists m l x image, i2_map_validb m = true /\ i2_load_validb m l = true /\
     b = im2col_pixels_box (Z.to_nat (i2_pixels m)) /\ dev4 m l (Z.of_nat tx) x image) \/
  (exists m l x image, i5_map_validb m = true /\ i5_load_validb m l = true /\
     b = im2col_pixels_box (Z.to_nat (i5_pixels m)) /\ dev5 m l (Z.of_nat tx) x image).

Theorem tma_loads_mixed : forall tile dev4 dev5,
  ptx_tma_box_bytes tile -> tma_im2col_conformance dev4 -> tma_im2col5_conformance dev5 ->
  ptx_tma_box_bytes (mixed_tma_device tile dev4 dev5).
Proof.
  intros tile dev4 dev5 P4 [C4 _] [C5 _] b tx Hb [H|[(m & l & x & im & Hm & Hl & -> & H)|(m & l & x & im & Hm & Hl & -> & H)]].
  - exact (P4 b tx Hb H).
  - specialize (C4 m l _ x im Hm Hl H). unfold i2_tx_bytes in C4. cbn [tb_box_bytes im2col_pixels_box].
    unfold im2col_box_bytes. lia.
  - specialize (C5 m l _ x im Hm Hl H). unfold i5_tx_bytes in C5. cbn [tb_box_bytes im2col_pixels_box].
    unfold im2col_box_bytes. lia.
Qed.

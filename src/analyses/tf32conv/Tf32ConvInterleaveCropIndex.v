(** Relate cropping a padded dense interleave to the write-once scatter. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Analyses.tf32conv Require Import Tf32ConvInterleaveTemplate Tf32ConvInterleaveCrop
  Tf32ConvInterleaveIndex Tf32ConvPackedInterleaveIndex.
Open Scope Z_scope.

Lemma tgi_crop_dimensions : forall l c, tgi_crop_validb l (Some c) = true ->
  tgl_sh l = 2 /\ tgl_sw l = 2 /\ crop_full_h c = tgl_hq l * 2 /\ crop_full_w c = tgl_wq l * 2 /\
  0 < crop_h c <= crop_full_h c + 1 /\ 0 < crop_w c <= crop_full_w c /\
  0 < crop_capacity c < 4611686018427387904.
Proof.
  intros l c H. cbn [tgi_crop_validb] in H. repeat rewrite andb_true_iff in H.
  repeat rewrite Z.eqb_eq in H. repeat rewrite Z.ltb_lt in H. repeat rewrite Z.leb_le in H. tauto.
Qed.

Lemma tgi_crop_scatter : forall oc op l c r j,
  tgi_layout_facts oc op l -> tgi_crop_validb l (Some c) = true ->
  0 <= r -> 0 <= j < op ->
  crop_address c (tgi_address oc l r j) =
    packed_interleave_store (tgl_oct l) (crop_h c) (crop_w c) (tgl_wq l) (tgl_hp l) r j.
Proof.
  intros oc op l c r j Layout Crop R J.
  destruct (tgi_row_digits _ _ _ Layout r R) as [Wp [C [Img _]]].
  destruct (tgi_position_digits _ _ _ Layout j J) as [Qh [Qw _]].
  destruct Layout as [Oct Wq Hq Sh Hp Sw OC OP].
  destruct (tgi_crop_dimensions _ _ Crop) as [SH [SW [PH [PW _]]]].
  unfold crop_address, packed_interleave_store, tgi_address.
  rewrite SH, SW in *. replace (2 * tgl_oct l) with oc by lia.
  set (n := r / oc * tgl_oct l + (r mod oc) mod tgl_oct l).
  set (h := 2 * (j / tgl_wq l) + tgl_hp l).
  set (w := 2 * (j mod tgl_wq l) + (r mod oc) / tgl_oct l).
  assert (A : ((((n * tgl_hq l + j / tgl_wq l) * 2 + tgl_hp l) * tgl_wq l +
    j mod tgl_wq l) * 2 + (r mod oc) / tgl_oct l) =
    (n * crop_full_h c + h) * crop_full_w c + w) by (unfold h,w; rewrite PH,PW; ring).
  rewrite A.
  destruct (tgi_digit (n * crop_full_h c + h) w (crop_full_w c) ltac:(unfold w; lia)) as [DW MW].
  destruct (tgi_digit n h (crop_full_h c) ltac:(unfold h; lia)) as [DH MH].
  rewrite DW, MW, DH, MH. reflexivity.
Qed.

Definition tgi_output_span l crop :=
  match crop with None => tgi_span l | Some c => tgl_oct l * crop_h c * crop_w c end.

Lemma tgi_crop_address_bound : forall oc op l crop rows r j a,
  tgi_layout_facts oc op l -> tgi_crop_validb l crop = true ->
  0 <= r < rows -> 0 <= j < op -> tgi_store_address crop (tgi_address oc l r j) = Some a ->
  0 <= a < ((rows-1)/oc+1) * tgi_output_span l crop.
Proof.
  intros oc op l [c|] rows r j a Layout Crop R J Hit.
  - cbn [tgi_store_address] in Hit. rewrite (tgi_crop_scatter oc op l c r j Layout Crop ltac:(lia) J) in Hit.
    destruct Layout as [Oct Wq Hq Sh Hp Sw OC OP].
    destruct (tgi_crop_dimensions _ _ Crop) as [SH [SW [_ [_ [H [W _]]]]]].
    set (images := (rows-1)/oc+1).
    assert (RR : 0 <= r < images*(2*tgl_oct l)).
    { replace (2*tgl_oct l) with oc by nia. unfold images.
      assert (0 < oc) by nia. pose proof (Z.mod_pos_bound (rows-1) oc H0).
      pose proof (Z.div_mod (rows-1) oc ltac:(lia)). nia. }
    destruct (packed_interleave_store_gather _ _ _ _ Oct (proj1 H) (proj1 W) Wq images (tgl_hp l) r j a
      ltac:(lia) RR ltac:(lia) Hit) as [Bound _]. cbn [tgi_output_span]; fold images. nia.
  - injection Hit as <-. exact (tgi_address_bound _ _ _ Layout _ _ _ R J).
Qed.

Lemma tgi_live_address_injective : forall oc op l crop r j r' j' a,
  tgi_layout_facts oc op l -> tgi_crop_validb l crop = true ->
  0 <= r -> 0 <= r' -> 0 <= j < op -> 0 <= j' < op ->
  tgi_store_address crop (tgi_address oc l r j) = Some a ->
  tgi_store_address crop (tgi_address oc l r' j') = Some a -> r = r' /\ j = j'.
Proof.
  intros oc op l [c|] r j r' j' a Layout Crop R R' J J' H H'.
  - cbn [tgi_store_address] in H,H'.
    rewrite (tgi_crop_scatter _ _ _ _ _ _ Layout Crop R J) in H.
    rewrite (tgi_crop_scatter _ _ _ _ _ _ Layout Crop R' J') in H'.
    destruct Layout as [Oct Wq Hq Sh Hp Sw OC OP].
    destruct (tgi_crop_dimensions _ _ Crop) as [SH [SW [_ [_ [PH [PW _]]]]]].
    pose proof (packed_interleave_store_gather _ _ _ _ Oct (proj1 PH) (proj1 PW) Wq) as Decode.
    destruct (Decode (r+r'+1) (tgl_hp l) r j a ltac:(lia) ltac:(nia) ltac:(lia) H) as [_ D].
    destruct (Decode (r+r'+1) (tgl_hp l) r' j' a ltac:(lia) ltac:(nia) ltac:(lia) H') as [_ D'].
    rewrite D in D'; injection D' as -> ->; auto.
  - injection H as <-. injection H' as E.
    apply (tgi_address_injective _ _ _ Layout); auto.
Qed.

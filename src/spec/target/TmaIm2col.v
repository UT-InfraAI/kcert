(** * The TMA im2col load premise of h100@v0 (adopted 2026-11-17, pending device validation)

    A tensor map encoded by [cuTensorMapEncodeIm2col] describes a rank-4 packed NHWC FP32 tensor (extents
    [(C, W, H, N)], innermost first), a pixel bounding box given by its lower and upper corners in [W] and [H], the
    channels per pixel and the pixels per column. A load
    [cp.async.bulk.tensor.4d.shared::cluster.global.im2col.mbarrier::complete_tx::bytes [dst], [map, {c, w, h, n}],
    [mbar], {ow, oh}] copies a box of [pixels] rows by [channels] words into shared memory: row [i] is the [i]-th
    pixel of the bounding box after the pixel [(w, h, n)], counting [W] fastest, then [H], then [N] (a row of the
    output of a convolution of unit stride, crossing output rows and images), shifted by the im2col offsets
    [(ow, oh)] (the filter tap); an element outside the tensor is [+0] (the padding). The load completes on the
    mbarrier [mbar], to whose current phase it contributes its bytes as transactions ([complete_tx]).

    The premise is narrow: it is stated only for what the im2col form of the direct TF32 [wgmma] convolution uses
    (analyses/wgmma/WgmmaConvPlan.v, [wc_im2col_adopted]) and what the im2col litmus checks on a device
    (docs/validation/h100_device_premises/, test/native/check_h100_tma_im2col.py):
    - FP32, rank 4, element strides 1 (a convolution of unit stride), no interleave, out-of-bounds fill none
      ([+0]), [SWIZZLE_128B], [32] channels per pixel (one 128-byte swizzle row per pixel), at most [256] pixels;
    - [C] a positive multiple of [32] and a channel start [c] that is a multiple of [32] with [c + 32 <= C];
    - corners and offsets in the small ranges below (corners in [[-16, 15]], offsets in [[0, 15]]);
    - a base pixel inside the bounding box, an image [n < N];
    - a destination [dst] that is a 1024-byte multiple (the swizzle pattern's start: the hardware swizzles relative
      to the address, which for these destinations is the documented row phase; the shifted-descriptor premise of
      spec/target/WgmmaSwizzleShift.v was refuted on a device, so nothing is claimed about other starts).

    It states two things of [device m l tx x image]: the load of map [m] issued as [l], from the global words [x]
    (by element index), signals [tx] bytes on its mbarrier, and [image] is shared memory (by byte address) as a
    thread reads it after it waited for that mbarrier phase:
    - completion ([i2_completes]): the load signals exactly [128 * pixels] bytes, its whole box, so an [expect_tx]
      that counts the box makes the phase complete only after the load;
    - placement ([i2_places]): element [(i, c)] of the box (pixel [i], channel [c < 32]) is at the 128-byte swizzle
      [wg_xor_swizzle 3] of [dst + 128 i + 4 c] (the [wgmma] model's address map, spec/machine/WgmmaTf32Contraction.v:
      bits 4-6 XORed with bits 7-9), and holds the global word of pixel [i] at channel [c_start + c] when that pixel
      shifted by the offsets is inside the tensor, else [+0] ([i2_value]).

    [device] is a parameter of the theorems that use the premise, never an axiom. The model has no notion of time:
    the premise states the result. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.machine Require Import WgmmaTf32Contraction.
Open Scope Z_scope.

(** ** The tensor map and the load *)
Record im2col_map := {
  i2_channels:Z; i2_width:Z; i2_height:Z; i2_images:Z;  (* extents (C, W, H, N), packed NHWC *)
  i2_lower_w:Z; i2_lower_h:Z;                            (* pixelBoxLowerCorner (W, H) *)
  i2_upper_w:Z; i2_upper_h:Z;                            (* pixelBoxUpperCorner (W, H) *)
  i2_pixels:Z                                            (* pixelsPerColumn; channelsPerPixel is 32 *)
}.
Record im2col_load := {
  i2_dst:Z;                                              (* shared byte address of the box *)
  i2_c:Z; i2_w:Z; i2_h:Z; i2_n:Z;                        (* tensor coordinates of the instruction *)
  i2_off_w:Z; i2_off_h:Z                                 (* im2col offsets *)
}.
(** The bounding box extents: [W + upper - lower] (for a convolution of unit stride, padding [p], filter [k] and
    dilation [d], with corners [-p] and [p - (k-1) d], the output extent). *)
Definition i2_box_w m := i2_width m+i2_upper_w m-i2_lower_w m.
Definition i2_box_h m := i2_height m+i2_upper_h m-i2_lower_h m.
Definition i2_tx_bytes m := 128*i2_pixels m.
Definition i2_cornerb v := (-16<=?v) && (v<=?15).
Definition i2_offsetb v := (0<=?v) && (v<=?15).
Definition i2_map_validb m :=
  (32<=?i2_channels m) && (i2_channels m mod 32=?0) && (0<?i2_width m) && (0<?i2_height m) && (0<?i2_images m) &&
  i2_cornerb (i2_lower_w m) && i2_cornerb (i2_lower_h m) && i2_cornerb (i2_upper_w m) && i2_cornerb (i2_upper_h m) &&
  (0<?i2_box_w m) && (0<?i2_box_h m) && (0<?i2_pixels m) && (i2_pixels m<=?256).
Definition i2_load_validb m l :=
  (0<=?i2_dst l) && (i2_dst l mod 1024=?0) && (i2_dst l+i2_tx_bytes m<=?2^18) &&
  (0<=?i2_c l) && (i2_c l mod 32=?0) && (i2_c l+32<=?i2_channels m) &&
  (i2_lower_w m<=?i2_w l) && (i2_w l<?i2_lower_w m+i2_box_w m) &&
  (i2_lower_h m<=?i2_h l) && (i2_h l<?i2_lower_h m+i2_box_h m) &&
  (0<=?i2_n l) && (i2_n l<?i2_images m) && i2_offsetb (i2_off_w l) && i2_offsetb (i2_off_h l).

(** ** Row [i] of the box: the [i]-th pixel of the bounding box after the base pixel, [W] fastest *)
Definition i2_linear m l i := (i2_n l*i2_box_h m+(i2_h l-i2_lower_h m))*i2_box_w m+(i2_w l-i2_lower_w m)+i.
Definition i2_pixel_n m l i := i2_linear m l i/(i2_box_h m*i2_box_w m).
Definition i2_pixel_h m l i := i2_lower_h m+(i2_linear m l i/i2_box_w m) mod i2_box_h m.
Definition i2_pixel_w m l i := i2_lower_w m+i2_linear m l i mod i2_box_w m.
(** The global element index of channel [c] of row [i], when the pixel shifted by the offsets is in the tensor. *)
Definition i2_element m l i c : option Z :=
  let n:=i2_pixel_n m l i in let h:=i2_pixel_h m l i+i2_off_h l in let w:=i2_pixel_w m l i+i2_off_w l in
  if (n<?i2_images m) && (0<=?h) && (h<?i2_height m) && (0<=?w) && (w<?i2_width m)
  then Some (((n*i2_height m+h)*i2_width m+w)*i2_channels m+i2_c l+c) else None.
Definition i2_value m (x:Z->Z) l i c : Z := match i2_element m l i c with Some e=>x e | None=>0 end.
(** The shared byte address of element [(i, c)]: [SWIZZLE_128B] of the row-major box at a 1024-byte aligned [dst]. *)
Definition i2_address l i c : Z := wg_xor_swizzle 3 (i2_dst l+128*i+4*c).

(** ** The premise *)
Definition i2_completes (device:im2col_map->im2col_load->Z->(Z->Z)->(Z->Z)->Prop) : Prop :=
  forall m l tx x image,i2_map_validb m=true -> i2_load_validb m l=true -> device m l tx x image -> tx=i2_tx_bytes m.
Definition i2_places (device:im2col_map->im2col_load->Z->(Z->Z)->(Z->Z)->Prop) : Prop :=
  forall m l tx x image,i2_map_validb m=true -> i2_load_validb m l=true -> device m l tx x image ->
  forall i c,0<=i<i2_pixels m -> 0<=c<32 -> image (i2_address l i c)=i2_value m x l i c.
Definition tma_im2col_conformance device : Prop := i2_completes device /\ i2_places device.
(** The h100@v0 instance: adopted 2026-11-17, pending device validation. *)
Definition h100_tma_im2col_conformance device : Prop := tma_im2col_conformance device.

(** ** Facts of the model (no premise) *)
Lemma i2_load_valid_facts : forall m l,i2_load_validb m l=true ->
  0<=i2_dst l /\ i2_dst l mod 1024=0 /\ i2_dst l+i2_tx_bytes m<=2^18 /\ 0<=i2_c l /\ i2_c l mod 32=0 /\
  i2_c l+32<=i2_channels m /\ i2_lower_w m<=i2_w l<i2_lower_w m+i2_box_w m /\
  i2_lower_h m<=i2_h l<i2_lower_h m+i2_box_h m /\ 0<=i2_n l<i2_images m /\ 0<=i2_off_w l<=15 /\ 0<=i2_off_h l<=15.
Proof.
  intros m l V;unfold i2_load_validb,i2_offsetb in V;repeat rewrite andb_true_iff in V.
  repeat match goal with H:_/\_ |- _=>destruct H end.
  repeat match goal with H:(_<=?_)=true |- _=>apply Z.leb_le in H | H:(_<?_)=true |- _=>apply Z.ltb_lt in H
    | H:(_=?_)=true |- _=>apply Z.eqb_eq in H end.
  repeat split;lia.
Qed.

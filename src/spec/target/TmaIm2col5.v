(** * The rank-5 TMA im2col load premise of h100@v0 (approved 2026-11-18, pending device validation)

    The rank-5 (volumetric) form of the premise of spec/target/TmaIm2col.v, for the direct TF32 [wgmma] convolution
    of a 3D tensor (KernelBench L2 #77 and the other 3D convolutions). A tensor map encoded by
    [cuTensorMapEncodeIm2col] with tensor rank 5 describes a packed NDHWC FP32 tensor (extents [(C, W, H, D, N)],
    innermost first), a pixel bounding box given by its lower and upper corners in [W], [H] and [D], the channels per
    pixel and the pixels per column. A load
    [cp.async.bulk.tensor.5d.shared::cluster.global.im2col.mbarrier::complete_tx::bytes [dst],
    [map, {c, w, h, d, n}], [mbar], {ow, oh, od}] copies a box of [pixels] rows by [channels] words into shared memory:
    row [i] is the [i]-th pixel of the bounding box after the pixel [(w, h, d, n)], counting [W] fastest, then [H],
    then [D], then [N] (a row of the output of a volumetric convolution of unit stride, crossing output rows, planes
    and volumes), shifted by the im2col offsets [(ow, oh, od)] (the filter tap); an element outside the tensor is [+0]
    (the padding). The load completes on the mbarrier [mbar], to whose current phase it contributes its bytes as
    transactions ([complete_tx]).

    The premise is narrow, and its class is the rank-4 class with one more spatial axis:
    - FP32, rank 5, element strides 1 (a convolution of unit stride), no interleave, out-of-bounds fill none ([+0]),
      [SWIZZLE_128B], [32] channels per pixel (one 128-byte swizzle row per pixel), at most [256] pixels;
    - [C] a positive multiple of [32] and a channel start [c] that is a multiple of [32] with [c + 32 <= C];
    - corners in [[-16, 15]] (the full rank-5 corner range of the PTX ISA) and offsets in [[0, 15]];
    - a base pixel inside the bounding box, a volume [n < N];
    - a destination [dst] that is a 1024-byte multiple.

    It states two things of [device m l tx x image], as the rank-4 premise does: the load of map [m] issued as [l],
    from the global words [x] (by element index), signals [tx] bytes on its mbarrier, and [image] is shared memory
    (by byte address) as a thread reads it after it waited for that mbarrier phase:
    - completion ([i5_completes]): the load signals exactly [128 * pixels] bytes, its whole box;
    - placement ([i5_places]): element [(i, c)] of the box (pixel [i], channel [c < 32]) is at the 128-byte swizzle
      [wg_xor_swizzle 3] of [dst + 128 i + 4 c], and holds the global word of pixel [i] at channel [c_start + c] when
      that pixel shifted by the offsets is inside the tensor, else [+0] ([i5_value]).

    The device litmus is test/native/check_h100_tma_im2col5.py. [device] is a parameter of the theorems that use the
    premise, never an axiom. The model has no notion of time: the premise states the result. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.machine Require Import WgmmaTf32Contraction.
Open Scope Z_scope.

(** ** The tensor map and the load *)
Record im2col5_map := {
  i5_channels:Z; i5_width:Z; i5_height:Z; i5_depth:Z; i5_volumes:Z;  (* extents (C, W, H, D, N), packed NDHWC *)
  i5_lower_w:Z; i5_lower_h:Z; i5_lower_d:Z;                           (* pixelBoxLowerCorner (W, H, D) *)
  i5_upper_w:Z; i5_upper_h:Z; i5_upper_d:Z;                           (* pixelBoxUpperCorner (W, H, D) *)
  i5_pixels:Z                                                         (* pixelsPerColumn; channelsPerPixel is 32 *)
}.
Record im2col5_load := {
  i5_dst:Z;                                                (* shared byte address of the box *)
  i5_c:Z; i5_w:Z; i5_h:Z; i5_d:Z; i5_n:Z;                  (* tensor coordinates of the instruction *)
  i5_off_w:Z; i5_off_h:Z; i5_off_d:Z                       (* im2col offsets *)
}.
(** The bounding box extents: [extent + upper - lower] on each spatial axis. *)
Definition i5_box_w m := i5_width m+i5_upper_w m-i5_lower_w m.
Definition i5_box_h m := i5_height m+i5_upper_h m-i5_lower_h m.
Definition i5_box_d m := i5_depth m+i5_upper_d m-i5_lower_d m.
Definition i5_tx_bytes m := 128*i5_pixels m.
Definition i5_cornerb v := (-16<=?v) && (v<=?15).
Definition i5_offsetb v := (0<=?v) && (v<=?15).
Definition i5_map_validb m :=
  (32<=?i5_channels m) && (i5_channels m mod 32=?0) && (0<?i5_width m) && (0<?i5_height m) && (0<?i5_depth m) &&
  (0<?i5_volumes m) &&
  i5_cornerb (i5_lower_w m) && i5_cornerb (i5_lower_h m) && i5_cornerb (i5_lower_d m) &&
  i5_cornerb (i5_upper_w m) && i5_cornerb (i5_upper_h m) && i5_cornerb (i5_upper_d m) &&
  (0<?i5_box_w m) && (0<?i5_box_h m) && (0<?i5_box_d m) && (0<?i5_pixels m) && (i5_pixels m<=?256).
Definition i5_load_validb m l :=
  (0<=?i5_dst l) && (i5_dst l mod 1024=?0) && (i5_dst l+i5_tx_bytes m<=?2^18) &&
  (0<=?i5_c l) && (i5_c l mod 32=?0) && (i5_c l+32<=?i5_channels m) &&
  (i5_lower_w m<=?i5_w l) && (i5_w l<?i5_lower_w m+i5_box_w m) &&
  (i5_lower_h m<=?i5_h l) && (i5_h l<?i5_lower_h m+i5_box_h m) &&
  (i5_lower_d m<=?i5_d l) && (i5_d l<?i5_lower_d m+i5_box_d m) &&
  (0<=?i5_n l) && (i5_n l<?i5_volumes m) &&
  i5_offsetb (i5_off_w l) && i5_offsetb (i5_off_h l) && i5_offsetb (i5_off_d l).

(** ** Row [i] of the box: the [i]-th pixel of the bounding box after the base pixel, [W] fastest, then [H], [D] *)
Definition i5_linear m l i :=
  ((i5_n l*i5_box_d m+(i5_d l-i5_lower_d m))*i5_box_h m+(i5_h l-i5_lower_h m))*i5_box_w m+(i5_w l-i5_lower_w m)+i.
Definition i5_pixel_n m l i := i5_linear m l i/(i5_box_d m*i5_box_h m*i5_box_w m).
Definition i5_pixel_d m l i := i5_lower_d m+(i5_linear m l i/(i5_box_h m*i5_box_w m)) mod i5_box_d m.
Definition i5_pixel_h m l i := i5_lower_h m+(i5_linear m l i/i5_box_w m) mod i5_box_h m.
Definition i5_pixel_w m l i := i5_lower_w m+i5_linear m l i mod i5_box_w m.
(** The global element index of channel [c] of row [i], when the pixel shifted by the offsets is in the tensor. *)
Definition i5_element m l i c : option Z :=
  let n:=i5_pixel_n m l i in let d:=i5_pixel_d m l i+i5_off_d l in
  let h:=i5_pixel_h m l i+i5_off_h l in let w:=i5_pixel_w m l i+i5_off_w l in
  if (n<?i5_volumes m) && (0<=?d) && (d<?i5_depth m) && (0<=?h) && (h<?i5_height m) && (0<=?w) && (w<?i5_width m)
  then Some ((((n*i5_depth m+d)*i5_height m+h)*i5_width m+w)*i5_channels m+i5_c l+c) else None.
Definition i5_value m (x:Z->Z) l i c : Z := match i5_element m l i c with Some e=>x e | None=>0 end.
(** The shared byte address of element [(i, c)]: [SWIZZLE_128B] of the row-major box at a 1024-byte aligned [dst]. *)
Definition i5_address l i c : Z := wg_xor_swizzle 3 (i5_dst l+128*i+4*c).

(** ** The premise *)
Definition i5_completes (device:im2col5_map->im2col5_load->Z->(Z->Z)->(Z->Z)->Prop) : Prop :=
  forall m l tx x image,i5_map_validb m=true -> i5_load_validb m l=true -> device m l tx x image -> tx=i5_tx_bytes m.
Definition i5_places (device:im2col5_map->im2col5_load->Z->(Z->Z)->(Z->Z)->Prop) : Prop :=
  forall m l tx x image,i5_map_validb m=true -> i5_load_validb m l=true -> device m l tx x image ->
  forall i c,0<=i<i5_pixels m -> 0<=c<32 -> image (i5_address l i c)=i5_value m x l i c.
Definition tma_im2col5_conformance device : Prop := i5_completes device /\ i5_places device.
(** The h100@v0 instance: approved 2026-11-18, pending device validation. *)
Definition h100_tma_im2col5_conformance device : Prop := tma_im2col5_conformance device.

(** ** Facts of the model (no premise) *)
Lemma i5_load_valid_facts : forall m l,i5_load_validb m l=true ->
  0<=i5_dst l /\ i5_dst l mod 1024=0 /\ i5_dst l+i5_tx_bytes m<=2^18 /\ 0<=i5_c l /\ i5_c l mod 32=0 /\
  i5_c l+32<=i5_channels m /\ i5_lower_w m<=i5_w l<i5_lower_w m+i5_box_w m /\
  i5_lower_h m<=i5_h l<i5_lower_h m+i5_box_h m /\ i5_lower_d m<=i5_d l<i5_lower_d m+i5_box_d m /\
  0<=i5_n l<i5_volumes m /\ 0<=i5_off_w l<=15 /\ 0<=i5_off_h l<=15 /\ 0<=i5_off_d l<=15.
Proof.
  intros m l V;unfold i5_load_validb,i5_offsetb in V;repeat rewrite andb_true_iff in V.
  repeat match goal with H:_/\_ |- _=>destruct H end.
  repeat match goal with H:(_<=?_)=true |- _=>apply Z.leb_le in H | H:(_<?_)=true |- _=>apply Z.ltb_lt in H
    | H:(_=?_)=true |- _=>apply Z.eqb_eq in H end.
  repeat split;lia.
Qed.

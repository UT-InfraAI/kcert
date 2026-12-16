(** * The strided rank-4 TMA im2col load premise of h100@v0 (#1648)

    The premise of spec/target/TmaIm2col.v for tensor maps with element strides above 1, as
    [contraction.strided_leaf conv_nhwc_splitk] encodes them for a strided convolution. The load, the mbarrier
    completion and the 128-byte swizzle are the ones stated there. The bounding box is walked in steps of the
    stride: pixel [q] of a dimension is at [lower + stride * q].

    It is stated only around what a GH200 was tested on (docs/validation/tma_im2col/: 13 maps, 6,656 loads,
    13,631,488 words, 0 wrong):
    - rank 4, strides 2, 3, 4, 7 or 8, the same in [W] and [H];
    - 64 pixels per column;
    - lower corners in [[-4, 0]], upper corners in [[-7, 0]], filters of at most 9 taps per dimension, and offsets
      inside the filter ([ [0, -lower - upper] ], since the corners are [-p] and [p - (k-1)]);
    - a base pixel on the stride grid.
    Every tested map has equal corners in [W] and [H]. Rank 5 was not tested with strides and is not covered.

    Discharged for [conv_nhwc_splitk] by [wcs_strided_im2col_discharges_premise] in
    [core/WgmmaConvSplitK.v] (emitted via the verified composite printer
    [analyses/staged/WgmmaConvSplitKComposite.v]). *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.target Require Import TmaIm2col.
Open Scope Z_scope.

(** A map of TmaIm2col.v and the element stride of its [W] and [H] dimensions. *)
Record im2col_strided_map := { i2s_map:im2col_map; i2s_stride:Z }.

(** Box extents: the number of stride steps in [W + upper - lower], rounded up. *)
Definition i2s_box_w m := (i2_box_w (i2s_map m)-1)/i2s_stride m+1.
Definition i2s_box_h m := (i2_box_h (i2s_map m)-1)/i2s_stride m+1.
Definition i2s_strideb v := (v=?2) || (v=?3) || (v=?4) || (v=?7) || (v=?8).
Definition i2s_cornersb lower upper := (-4<=?lower) && (lower<=?0) && (-7<=?upper) && (upper<=?0) && (-8<=?lower+upper).
Definition i2s_map_validb m :=
  i2_map_validb (i2s_map m) && i2s_strideb (i2s_stride m) && (i2_pixels (i2s_map m)=?64) &&
  i2s_cornersb (i2_lower_w (i2s_map m)) (i2_upper_w (i2s_map m)) &&
  i2s_cornersb (i2_lower_h (i2s_map m)) (i2_upper_h (i2s_map m)).
Definition i2s_load_validb m l :=
  i2_load_validb (i2s_map m) l &&
  ((i2_w l-i2_lower_w (i2s_map m)) mod i2s_stride m=?0) && ((i2_h l-i2_lower_h (i2s_map m)) mod i2s_stride m=?0) &&
  (i2_off_w l<=?-(i2_lower_w (i2s_map m)+i2_upper_w (i2s_map m))) &&
  (i2_off_h l<=?-(i2_lower_h (i2s_map m)+i2_upper_h (i2s_map m))).

(** ** Row [i] of the box: the [i]-th pixel on the stride grid after the base pixel, [W] fastest *)
Definition i2s_linear m l i :=
  (i2_n l*i2s_box_h m+(i2_h l-i2_lower_h (i2s_map m))/i2s_stride m)*i2s_box_w m+
  (i2_w l-i2_lower_w (i2s_map m))/i2s_stride m+i.
Definition i2s_pixel_n m l i := i2s_linear m l i/(i2s_box_h m*i2s_box_w m).
Definition i2s_pixel_h m l i := i2_lower_h (i2s_map m)+i2s_stride m*((i2s_linear m l i/i2s_box_w m) mod i2s_box_h m).
Definition i2s_pixel_w m l i := i2_lower_w (i2s_map m)+i2s_stride m*(i2s_linear m l i mod i2s_box_w m).
Definition i2s_element m l i c : option Z :=
  let t:=i2s_map m in
  let n:=i2s_pixel_n m l i in let h:=i2s_pixel_h m l i+i2_off_h l in let w:=i2s_pixel_w m l i+i2_off_w l in
  if (n<?i2_images t) && (0<=?h) && (h<?i2_height t) && (0<=?w) && (w<?i2_width t)
  then Some (((n*i2_height t+h)*i2_width t+w)*i2_channels t+i2_c l+c) else None.
Definition i2s_value m (x:Z->Z) l i c : Z := match i2s_element m l i c with Some e=>x e | None=>0 end.

(** ** The premise *)
Definition i2s_completes (device:im2col_strided_map->im2col_load->Z->(Z->Z)->(Z->Z)->Prop) : Prop :=
  forall m l tx x image,i2s_map_validb m=true -> i2s_load_validb m l=true -> device m l tx x image ->
  tx=i2_tx_bytes (i2s_map m).
Definition i2s_places (device:im2col_strided_map->im2col_load->Z->(Z->Z)->(Z->Z)->Prop) : Prop :=
  forall m l tx x image,i2s_map_validb m=true -> i2s_load_validb m l=true -> device m l tx x image ->
  forall i c,0<=i<i2_pixels (i2s_map m) -> 0<=c<32 -> image (i2_address l i c)=i2s_value m x l i c.
Definition tma_im2col_strided_conformance device : Prop := i2s_completes device /\ i2s_places device.
(** The h100@v0 instance. *)
Definition h100_tma_im2col_strided_conformance device : Prop := tma_im2col_strided_conformance device.

(** ** Facts of the model (no premise) *)
(** At stride 1 the placed value is the one of TmaIm2col.v. *)
Lemma i2s_value_unit_stride : forall t x l i c,
  i2s_value {|i2s_map:=t;i2s_stride:=1|} x l i c=i2_value t x l i c.
Proof.
  intros t x l i c.
  unfold i2s_value,i2_value,i2s_element,i2_element,i2s_pixel_n,i2_pixel_n,i2s_pixel_h,i2_pixel_h,i2s_pixel_w,i2_pixel_w,
    i2s_linear,i2_linear,i2s_box_w,i2s_box_h;cbn [i2s_map i2s_stride].
  rewrite !Z.div_1_r,!Z.mul_1_l,!Z.sub_add,Z.add_assoc;reflexivity.
Qed.

(** The stride-2 3 x 3 (padding 1) and 1 x 1 maps of the L3 recipes are in the class. *)
Example i2s_recipe_maps_valid :
  let m c w n lo up:={|i2s_map:={|i2_channels:=c;i2_width:=w;i2_height:=w;i2_images:=n;i2_lower_w:=lo;i2_lower_h:=lo;
    i2_upper_w:=up;i2_upper_h:=up;i2_pixels:=64|};i2s_stride:=2|} in
  i2s_map_validb (m 128 56 16 (-1) (-1))=true /\ i2s_map_validb (m 64 56 16 0 0)=true /\
  i2s_box_w (m 128 56 16 (-1) (-1))=28 /\ i2s_box_w (m 64 56 16 0 0)=28.
Proof. repeat split;reflexivity. Qed.

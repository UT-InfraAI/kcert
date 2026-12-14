(** * The hoisted fold store (#1381)

    emit/WgmmaPhaseStorePrinter.v prints the W-folded (sub-pixel) store of a phase convolution word by word: for each
    accumulator word it recomputes the plane coordinates of its pixel position [pos], their crop guards and the
    interleaved address ([wci_phase_scatter_prepare] with [wci_fold]). Its opt-in hoisted form
    ([wci_hoisted_tanh_scatter], requested as [contraction.tf32_wgmma [grid] ["conv-pingpong-hoisted"]]) splits the
    same computation into
    - a pixel part that depends on [pos] only, printed outside the word's row guard, where every word of the same
      pixel computes the same values: the H coordinate [y], its guard, the doubled W coordinate [dx], one W guard per
      W parity and the in-plane offset [y * width + dx];
    - a word part inside the row guard: the W parity [row mod 2], the stored NCHW row [row / 2], the W guard of that
      parity and the address [row / 2 * (height * width) + (y * width + dx) + row mod 2].

    [wci_hoisted_fold_store] is that split, read over the integers. [wci_hoisted_fold_store_correct] proves it is
    the fold store [wc_fold_store] for every nonnegative row and position: the same published words at the same
    addresses, and no word where the fold store has none. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Analyses.wgmma Require Import WgmmaConvPhaseLayout.
Local Open Scope Z_scope.

(** The pixel part: the H coordinate and the doubled W coordinate of position [pos], the H guard, the two W
    guards and the in-plane offset. *)
Record wci_hoisted_pixel := {
  whp_y:Z; whp_dx:Z; whp_hy:bool; whp_wx0:bool; whp_wx1:bool; whp_offset:Z }.

Definition wci_hoisted_pixel_of height width l pos : wci_hoisted_pixel :=
  let qy:=pos/wc_phase_pitch l in let qx:=pos mod wc_phase_pitch l in
  let y:=(qy-wc_phase_top l)*2+wc_phase_y l in let dx:=(qx-wc_phase_left l)*2 in
  {| whp_y:=y; whp_dx:=dx;
     whp_hy:=(wc_phase_top l <=? qy) && (y <? height);
     whp_wx0:=(wc_phase_left l <=? qx) && (dx <? width);
     whp_wx1:=(wc_phase_left l <=? qx) && (dx+1 <? width);
     whp_offset:=y*width+dx |}.

(** The word part: the W guard of the row's parity selected from the pixel part, and the address. *)
Definition wci_hoisted_word height width (p:wci_hoisted_pixel) row : option Z :=
  let parity:=row mod 2 in
  let wx:=if parity =? 0 then whp_wx0 p else whp_wx1 p in
  if whp_hy p && wx then Some (row/2*(height*width)+whp_offset p+parity) else None.

Definition wci_hoisted_fold_store height width l row pos : option Z :=
  wci_hoisted_word height width (wci_hoisted_pixel_of height width l pos) row.

Theorem wci_hoisted_fold_store_correct height width l row pos :
  0 <= row ->
  wci_hoisted_fold_store height width l row pos = wc_fold_store height width l row pos.
Proof.
  intros Row.
  unfold wci_hoisted_fold_store,wci_hoisted_word,wci_hoisted_pixel_of,wc_fold_store,wc_phase_store,wc_phase_axis.
  cbn [whp_y whp_dx whp_hy whp_wx0 whp_wx1 whp_offset wc_phase_pitch wc_phase_top wc_phase_left wc_phase_y wc_phase_x
    wc_fold_layout].
  set (qy:=pos/wc_phase_pitch l). set (qx:=pos mod wc_phase_pitch l).
  set (y:=(qy-wc_phase_top l)*2+wc_phase_y l). set (dx:=(qx-wc_phase_left l)*2).
  assert (P:0 <= row mod 2 < 2) by (apply Z.mod_pos_bound;lia).
  assert (Parity:(if row mod 2 =? 0 then (wc_phase_left l <=? qx) && (dx <? width)
                   else (wc_phase_left l <=? qx) && (dx+1 <? width))=
                 (wc_phase_left l <=? qx) && (dx+row mod 2 <? width)).
  { destruct (Z.eqb_spec (row mod 2) 0) as [E|E];[rewrite E,Z.add_0_r;reflexivity|].
    replace (row mod 2) with 1 by lia. reflexivity. }
  rewrite Parity.
  destruct ((wc_phase_top l <=? qy) && (y <? height));
  destruct ((wc_phase_left l <=? qx) && (dx+row mod 2 <? width));
  cbn [andb];try reflexivity.
  f_equal. ring.
Qed.

(** The pixel part does not read the row: every word of a pixel shares it. *)
Theorem wci_hoisted_pixel_shared height width l row row' pos :
  wci_hoisted_fold_store height width l row pos =
    wci_hoisted_word height width (wci_hoisted_pixel_of height width l pos) row /\
  wci_hoisted_fold_store height width l row' pos =
    wci_hoisted_word height width (wci_hoisted_pixel_of height width l pos) row'.
Proof. split;reflexivity. Qed.

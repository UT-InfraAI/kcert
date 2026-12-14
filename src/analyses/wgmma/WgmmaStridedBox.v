(** Source words of a planar strided TMA box. A tensor-map column groups
    [wc_ic] flattened input words and a filter row contains whole staging
    chunks. Tiled TMA fills an out-of-bounds spatial coordinate with zero. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import Tf32ConvContraction WgmmaConvContraction.
From Kcert.Analyses.wgmma Require Import WgmmaConvPlan.
Open Scope nat_scope.

Definition wc_rect_coordb (v:Z) (extent:nat) :=
  ((0<=?v) && (v<?Z.of_nat extent))%Z.

Definition wc_rect_input s (x:nat->Z) b oh ow kh j c :=
  let ic:=wc_ic s in let z:=wc_box_shift s+j*wc_chunk s in
  let row:=(Z.of_nat (oh*tg_stride_h s+kh*tg_dilation_h s)-Z.of_nat (tg_pad_h s))%Z in
  let col:=(Z.of_nat ow+Z.of_nat (z/ic)-Z.of_nat (wc_box_left s))%Z in
  if wc_rect_coordb row (tg_height s) && wc_rect_coordb col (tg_width s/ic)
  then x ((b*tg_height s+Z.to_nat row)*tg_width s+Z.to_nat col*ic+(z mod ic+c))
  else 0%Z.

Lemma wc_rect_coord_spec v extent : wc_rect_coordb v extent=true <-> (0<=v<Z.of_nat extent)%Z.
Proof. unfold wc_rect_coordb;rewrite andb_true_iff,Z.leb_le,Z.ltb_lt;tauto. Qed.

Lemma wc_rect_terms s kh jj :
  tg_kernel_d s=1 -> kh<tg_kernel_h s -> jj<tg_kernel_w s ->
  let k:=kh*tg_kernel_w s+jj in
  k<tg_taps s /\ tg_term_kh s k=kh /\ tg_term_kw s k=jj /\ tg_term_kd s k=0 /\ tg_term_channel s k=0.
Proof.
  intros KD H W k. assert (K:k<tg_taps s) by (unfold k,tg_taps;rewrite KD;nia).
  assert (D:k/tg_kernel_w s=kh) by (unfold k;rewrite Nat.div_add_l, Nat.div_small by lia;lia).
  assert (M:k mod tg_kernel_w s=jj) by
    (unfold k;rewrite Nat.add_comm,Nat.Div0.mod_add,Nat.mod_small by lia;reflexivity).
  unfold tg_term_kh,tg_term_kw,tg_term_kd,tg_term_channel.
  rewrite (Nat.mod_small k (tg_taps s)),D,M,Nat.mod_small,Nat.div_small,(Nat.div_small k (tg_taps s)) by lia.
  auto.
Qed.

Theorem wc_rect_input_source s x b oh ow kh j c :
  tg_depth s=1 -> tg_kernel_d s=1 -> tg_pad_d s=0 -> tg_in_channels s=1 -> tg_dilation_w s=1 ->
  0<wc_ic s -> 0<wc_chunk s -> wc_ic s mod wc_chunk s=0 -> tg_pad_w s mod wc_chunk s=0 ->
  tg_width s mod wc_ic s=0 -> kh<tg_kernel_h s -> j*wc_chunk s+c<tg_kernel_w s -> c<wc_chunk s ->
  wc_rect_input s x b oh ow kh j c =
  wc_virtual_raw s x b oh ow (kh*tg_kernel_w s+(j*wc_chunk s+c)).
Proof.
  intros Depth KD PD In DW IC Ch ICa Pa Width KH JW C.
  set (jj:=j*wc_chunk s+c) in *;set (k:=kh*tg_kernel_w s+jj).
  destruct (wc_rect_terms s kh jj KD KH JW) as [Kt [KHy [KWx [KDz Kc]]]]. fold k in Kt,KHy,KWx,KDz,Kc.
  assert (KT:(k<?tg_terms s)=true) by (apply Nat.ltb_lt;unfold tg_terms;rewrite In;lia).
  unfold wc_virtual_raw,wc_insideb,wc_spread_h,wc_spread_w,wc_spread_d,tg_input_at,tg_plane.
  rewrite KT,KHy,KWx,KDz,Kc,Depth,In,PD,DW. cbn [Nat.mul tg_axis_inb andb].
  fold (tg_axis_inb (tg_pad_h s) (tg_height s) (oh*tg_stride_h s+kh*tg_dilation_h s)).
  replace (jj*1) with jj by lia. change (tg_stride_w s) with (wc_ic s).
  set (vh:=oh*tg_stride_h s+kh*tg_dilation_h s).
  set (vw:=ow*wc_ic s+jj).
  unfold wc_rect_input. set (z:=wc_box_shift s+j*wc_chunk s).
  set (row:=(Z.of_nat vh-Z.of_nat (tg_pad_h s))%Z).
  set (col:=(Z.of_nat ow+Z.of_nat (z/wc_ic s)-Z.of_nat (wc_box_left s))%Z).
  set (r:=z mod wc_ic s+c).
  assert (R:r<wc_ic s) by (apply wc_strided_box_chunk_fits;assumption).
  assert (E:(col*Z.of_nat (wc_ic s)+Z.of_nat r=Z.of_nat vw-Z.of_nat (tg_pad_w s))%Z).
  { pose proof (wc_strided_box_column s ow j c IC) as A. cbv zeta in A; fold z col in A. unfold r,vw,jj;nia. }
  assert (Wf:tg_width s=(tg_width s/wc_ic s)*wc_ic s) by (pose proof (Nat.div_mod_eq (tg_width s) (wc_ic s));nia).
  assert (HB:wc_rect_coordb row (tg_height s)=tg_axis_inb (tg_pad_h s) (tg_height s) vh).
  { apply Bool.eq_true_iff_eq. unfold tg_axis_inb. rewrite wc_rect_coord_spec,andb_true_iff,Nat.leb_le,Nat.ltb_lt.
    unfold row;lia. }
  assert (WB:wc_rect_coordb col (tg_width s/wc_ic s)=tg_axis_inb (tg_pad_w s) (tg_width s) vw).
  { apply Bool.eq_true_iff_eq. unfold tg_axis_inb. rewrite wc_rect_coord_spec,andb_true_iff,Nat.leb_le,Nat.ltb_lt. nia. }
  fold vh row r;rewrite HB,WB. change (tg_axis_inb 0 1 0) with true. destruct (tg_axis_inb (tg_pad_h s) (tg_height s) vh) eqn:H,
    (tg_axis_inb (tg_pad_w s) (tg_width s) vw) eqn:W;cbn [andb];try reflexivity.
  apply wc_rect_coord_spec in HB,WB.
  f_equal. assert (Y:Z.to_nat row=vh-tg_pad_h s) by (unfold row in *;lia).
  assert (X:Z.to_nat col*wc_ic s+r=vw-tg_pad_w s) by nia.
  rewrite Y. nia.
Qed.

Lemma wc_rect_weight_source s oc kh j c : tg_weight_flipped s=false ->
  tg_weight_index s oc (kh*tg_kernel_w s+(j*wc_chunk s+c)) =
  oc*tg_terms s+kh*tg_kernel_w s+j*wc_chunk s+c.
Proof. intro Direct;unfold tg_weight_index;rewrite Direct;lia. Qed.

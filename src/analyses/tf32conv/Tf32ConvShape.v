(** Shape facts of an accepted TF32 convolution and the ranges of its indices. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Arith.Arith Lia.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout.
Open Scope nat_scope.

Record tg_axis_facts extent kernel stride dilation pad : Prop := {
  tgx_kernel:0<kernel;
  tgx_stride:0<stride;
  tgx_dilation:0<dilation;
  tgx_pad:pad<extent;
  tgx_window:dilation*(kernel-1)+1<=extent+2*pad;
  tgx_stride_le:stride<=extent+2*pad;
  tgx_dilation_le:dilation<=extent+2*pad}.
Record tg_shape_facts s : Prop := {
  tgs_oc8:tg_out_channels s mod 8=0;
  tgs_oc:0<tg_out_channels s<=tg_channel_limit;
  tgs_ic:0<tg_in_channels s;
  tgs_d:tg_axis_facts (tg_depth s) (tg_kernel_d s) (tg_stride_d s) (tg_dilation_d s) (tg_pad_d s);
  tgs_h:tg_axis_facts (tg_height s) (tg_kernel_h s) (tg_stride_h s) (tg_dilation_h s) (tg_pad_h s);
  tgs_w:tg_axis_facts (tg_width s) (tg_kernel_w s) (tg_stride_w s) (tg_dilation_w s) (tg_pad_w s);
  tgs_terms:tg_terms s<=tg_term_limit}.
Lemma tg_axis_validb_facts : forall extent kernel stride dilation pad,
  tg_axis_validb extent kernel stride dilation pad=true -> tg_axis_facts extent kernel stride dilation pad.
Proof.
  intros extent kernel stride dilation pad Valid;unfold tg_axis_validb in Valid;repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[[[[[K S] D] P] W] Sl] Dl];apply Nat.ltb_lt in K,S,D,P;apply Nat.leb_le in W,Sl,Dl;constructor;assumption.
Qed.
Lemma tg_shape_validb_facts : forall s,tg_shape_validb s=true -> tg_shape_facts s.
Proof.
  intros s Valid;unfold tg_shape_validb in Valid;repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[[[[[[O16 Opos] Omax] Ipos] D] H] W] Terms].
  apply Nat.eqb_eq in O16;apply Nat.ltb_lt in Opos,Ipos;apply Nat.leb_le in Omax,Terms.
  constructor;try lia;apply tg_axis_validb_facts;assumption.
Qed.

(** ** One axis *)
Section Axis.
Variables extent kernel stride dilation pad:nat.
Hypothesis Axis:tg_axis_facts extent kernel stride dilation pad.
Lemma tg_axis_extent_positive : 0<extent.
Proof. pose proof (tgx_pad _ _ _ _ _ Axis);lia. Qed.
Lemma tg_axis_out_positive : 0<tg_axis_out extent kernel stride dilation pad.
Proof. unfold tg_axis_out;lia. Qed.
(** The last tap of the last output stays inside the padded extent. *)
Lemma tg_axis_spread_bound : forall o k,o<tg_axis_out extent kernel stride dilation pad -> k<kernel ->
  o*stride+k*dilation<extent+2*pad.
Proof.
  intros o k O K;pose proof (tgx_stride _ _ _ _ _ Axis) as S;pose proof (tgx_window _ _ _ _ _ Axis) as Wd.
  pose proof (tgx_dilation _ _ _ _ _ Axis) as Dl.
  unfold tg_axis_out in O.
  assert (Oq:o<=(extent+2*pad-dilation*(kernel-1)-1)/stride) by lia.
  assert (Om:o*stride<=extent+2*pad-dilation*(kernel-1)-1).
  { apply (Nat.le_trans _ (((extent+2*pad-dilation*(kernel-1)-1)/stride)*stride));[apply Nat.mul_le_mono_r;exact Oq|].
    rewrite Nat.mul_comm;apply Nat.Div0.mul_div_le. }
  assert (k*dilation<=dilation*(kernel-1)) by (rewrite Nat.mul_comm;apply Nat.mul_le_mono_l;lia).
  lia.
Qed.
Lemma tg_axis_out_le : tg_axis_out extent kernel stride dilation pad<=extent+2*pad.
Proof.
  pose proof (tg_axis_out_positive) as O.
  pose proof (tg_axis_spread_bound (tg_axis_out extent kernel stride dilation pad-1) 0 ltac:(lia)
    ltac:(pose proof (tgx_kernel _ _ _ _ _ Axis);lia)) as B.
  pose proof (tgx_stride _ _ _ _ _ Axis);nia.
Qed.
(** An axis without padding is always inside. *)
Lemma tg_axis_unpadded_inside : forall o k,pad=0 -> o<tg_axis_out extent kernel stride dilation pad -> k<kernel ->
  tg_axis_inb pad extent (o*stride+k*dilation)=true.
Proof.
  intros o k P O K;pose proof (tg_axis_spread_bound o k O K);unfold tg_axis_inb;subst pad.
  apply Bool.andb_true_iff;split;[apply Nat.leb_le;lia|apply Nat.ltb_lt;lia].
Qed.
End Axis.
Lemma tg_axis_inb_spec : forall pad extent v,tg_axis_inb pad extent v=true <-> pad<=v<pad+extent.
Proof.
  intros pad extent v;unfold tg_axis_inb;rewrite Bool.andb_true_iff,Nat.leb_le,Nat.ltb_lt;tauto.
Qed.

Section Shape.
Variable s:tg_shape.
Hypothesis Shape:tg_shape_facts s.

Lemma tg_extents_positive : 0<tg_depth s /\ 0<tg_height s /\ 0<tg_width s.
Proof using Shape.
  split;[apply (tg_axis_extent_positive _ _ _ _ _ (tgs_d _ Shape))|].
  split;[apply (tg_axis_extent_positive _ _ _ _ _ (tgs_h _ Shape))|apply (tg_axis_extent_positive _ _ _ _ _ (tgs_w _ Shape))].
Qed.
Lemma tg_kernels_positive : 0<tg_kernel_d s /\ 0<tg_kernel_h s /\ 0<tg_kernel_w s.
Proof using Shape.
  split;[apply (tgx_kernel _ _ _ _ _ (tgs_d _ Shape))|].
  split;[apply (tgx_kernel _ _ _ _ _ (tgs_h _ Shape))|apply (tgx_kernel _ _ _ _ _ (tgs_w _ Shape))].
Qed.
Lemma tg_taps_positive : 0<tg_taps s.
Proof using Shape.
  unfold tg_taps;destruct tg_kernels_positive as [A [B C]].
  apply Nat.mul_pos_pos;[apply Nat.mul_pos_pos|];lia.
Qed.
Lemma tg_plane_positive : 0<tg_plane s.
Proof using Shape.
  unfold tg_plane;destruct tg_extents_positive as [A [B C]].
  apply Nat.mul_pos_pos;[apply Nat.mul_pos_pos|];lia.
Qed.
Lemma tg_out_positive : 0<tg_out_d s /\ 0<tg_out_h s /\ 0<tg_out_w s.
Proof using Shape. unfold tg_out_d,tg_out_h,tg_out_w;split;[|split];apply tg_axis_out_positive. Qed.
Lemma tg_out_plane_positive : 0<tg_out_plane s.
Proof using Shape. unfold tg_out_plane;destruct tg_out_positive as [A [B C]];apply Nat.mul_pos_pos;[apply Nat.mul_pos_pos|];lia. Qed.
Lemma tg_terms_positive : 0<tg_terms s.
Proof using Shape. unfold tg_terms;pose proof tg_taps_positive;pose proof (tgs_ic _ Shape);apply Nat.mul_pos_pos;lia. Qed.

(** Coordinates of a term and of a position are inside the kernel and output dims. *)
Lemma tg_term_ranges : forall k,k<tg_terms s ->
  tg_term_channel s k<tg_in_channels s /\ tg_term_kd s k<tg_kernel_d s /\ tg_term_kh s k<tg_kernel_h s /\
  tg_term_kw s k<tg_kernel_w s.
Proof using Shape.
  intros k K;pose proof tg_taps_positive as T;destruct tg_kernels_positive as [Kd [Kh Kw]].
  unfold tg_term_channel,tg_term_kd,tg_term_kh,tg_term_kw,tg_terms,tg_taps in *.
  set (KD:=tg_kernel_d s) in *;set (KH:=tg_kernel_h s) in *;set (KW:=tg_kernel_w s) in *.
  pose proof (Nat.mod_upper_bound k (KD*KH*KW) ltac:(lia)) as Tap.
  split;[apply Nat.Div0.div_lt_upper_bound;lia|].
  split;[apply Nat.Div0.div_lt_upper_bound,Nat.Div0.div_lt_upper_bound;nia|].
  split;apply Nat.mod_upper_bound;lia.
Qed.
Lemma tg_pos_ranges : forall p,p<tg_out_plane s ->
  tg_pos_d s p<tg_out_d s /\ tg_pos_h s p<tg_out_h s /\ tg_pos_w s p<tg_out_w s.
Proof using Shape.
  intros p P;destruct tg_out_positive as [D0 [H0 W0]];unfold tg_pos_d,tg_pos_h,tg_pos_w,tg_out_plane in *.
  split;[apply Nat.Div0.div_lt_upper_bound;apply Nat.Div0.div_lt_upper_bound;nia|].
  split;apply Nat.mod_upper_bound;lia.
Qed.
(** Every padded coordinate of a term of an output lies below [extent + 2*pad]. *)
Lemma tg_spread_bounds : forall p k,p<tg_out_plane s -> k<tg_terms s ->
  tg_spread_d s p k<tg_depth s+2*tg_pad_d s /\ tg_spread_h s p k<tg_height s+2*tg_pad_h s /\
  tg_spread_w s p k<tg_width s+2*tg_pad_w s.
Proof using Shape.
  intros p k P K;destruct (tg_term_ranges k K) as [_ [Kd [Kh Kw]]];destruct (tg_pos_ranges p P) as [Pd [Ph Pw]].
  unfold tg_spread_d,tg_spread_h,tg_spread_w.
  split;[apply (tg_axis_spread_bound _ _ _ _ _ (tgs_d _ Shape));assumption|].
  split;[apply (tg_axis_spread_bound _ _ _ _ _ (tgs_h _ Shape));assumption|].
  apply (tg_axis_spread_bound _ _ _ _ _ (tgs_w _ Shape));assumption.
Qed.

(** The in-batch input index of an inside term is below [IC * PLANE]. *)
Lemma tg_input_at_batch : forall b ic vd vh vw,tg_input_at s b ic vd vh vw=b*(tg_in_channels s*tg_plane s)+tg_input_at s 0 ic vd vh vw.
Proof using Shape. intros;unfold tg_input_at;nia. Qed.
Lemma tg_input_index_batch : forall b p k,tg_input_index s b p k=b*(tg_in_channels s*tg_plane s)+tg_input_index s 0 p k.
Proof using Shape. intros;unfold tg_input_index;apply tg_input_at_batch. Qed.
Lemma tg_input_at_bound : forall ic vd vh vw,ic<tg_in_channels s ->
  tg_axis_inb (tg_pad_d s) (tg_depth s) vd=true -> tg_axis_inb (tg_pad_h s) (tg_height s) vh=true ->
  tg_axis_inb (tg_pad_w s) (tg_width s) vw=true -> tg_input_at s 0 ic vd vh vw<tg_in_channels s*tg_plane s.
Proof using Shape.
  intros ic vd vh vw Ic Id Ih Iw;apply tg_axis_inb_spec in Id,Ih,Iw.
  unfold tg_input_at,tg_plane.
  set (D:=tg_depth s) in *;set (H:=tg_height s) in *;set (W:=tg_width s) in *.
  set (a:=vd-tg_pad_d s);set (bb:=vh-tg_pad_h s);set (c:=vw-tg_pad_w s).
  assert (A:a<D) by (unfold a;lia);assert (B:bb<H) by (unfold bb;lia);assert (C:c<W) by (unfold c;lia).
  assert (AH:a*H+bb<D*H) by (assert ((a+1)*H<=D*H) by (apply Nat.mul_le_mono_r;lia);nia).
  assert ((a*H+bb)*W+c<D*H*W) by (assert ((a*H+bb+1)*W<=D*H*W) by (apply Nat.mul_le_mono_r;lia);nia).
  assert (ic+1<=tg_in_channels s) by lia.
  nia.
Qed.
Lemma tg_insideb_axes : forall p k,tg_insideb s p k=true ->
  tg_axis_inb (tg_pad_d s) (tg_depth s) (tg_spread_d s p k)=true /\ tg_axis_inb (tg_pad_h s) (tg_height s) (tg_spread_h s p k)=true /\
  tg_axis_inb (tg_pad_w s) (tg_width s) (tg_spread_w s p k)=true.
Proof using Shape. intros p k I;unfold tg_insideb in I;repeat rewrite Bool.andb_true_iff in I;tauto. Qed.
Lemma tg_input_index_bound : forall p k,k<tg_terms s -> tg_insideb s p k=true ->
  tg_input_index s 0 p k<tg_in_channels s*tg_plane s.
Proof using Shape.
  intros p k K I;destruct (tg_term_ranges k K) as [Ic _];destruct (tg_insideb_axes p k I) as [A [B C]].
  unfold tg_input_index;apply tg_input_at_bound;assumption.
Qed.
(** Every weight index of a channel and term, in either layout, is below [OC * K]. *)
Lemma tg_weight_index_bound : forall oc k,oc<tg_out_channels s -> k<tg_terms s ->
  tg_weight_index s oc k<tg_out_channels s*tg_terms s.
Proof using Shape.
  intros oc k O K;unfold tg_weight_index.
  destruct (tg_term_ranges k K) as [Ic _];pose proof tg_taps_positive as T.
  pose proof (Nat.mod_upper_bound k (tg_taps s) ltac:(lia)) as M.
  unfold tg_terms in *.
  destruct (tg_weight_flipped s);[|nia].
  set (q:=tg_term_channel s k) in *;set (X:=q*tg_out_channels s+oc).
  assert (R:X+1<=tg_out_channels s*tg_in_channels s).
  { assert ((q+1)*tg_out_channels s<=tg_in_channels s*tg_out_channels s) by (apply Nat.mul_le_mono_r;lia).
    unfold X;nia. }
  assert ((X+1)*tg_taps s<=tg_out_channels s*tg_in_channels s*tg_taps s) by (apply Nat.mul_le_mono_r;exact R).
  assert (E:(X+1)*tg_taps s=X*tg_taps s+tg_taps s) by ring.
  assert (F:tg_out_channels s*(tg_in_channels s*tg_taps s)=tg_out_channels s*tg_in_channels s*tg_taps s) by ring.
  lia.
Qed.
End Shape.

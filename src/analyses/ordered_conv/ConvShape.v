(** Shape facts of an accepted strict 2D/3D convolution (#434) and the ranges of its indices. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Arith.Arith Lia.
From Kcert.Spec.machine Require Import OrderedTileConv.
Open Scope nat_scope.

Record oc_shape_facts s : Prop := {
  ocs_oc:0<oc_out_channels s;
  ocs_ic:0<oc_in_channels s;
  ocs_kd:0<oc_kernel_d s<=oc_depth s;
  ocs_kh:0<oc_kernel_h s<=oc_height s;
  ocs_kw:0<oc_kernel_w s<=oc_width s}.
Lemma oc_shape_validb_facts : forall s,oc_shape_validb s=true -> oc_shape_facts s.
Proof.
  intros s Valid;unfold oc_shape_validb in Valid;repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[[[[[[Opos Ipos] Kd0] Kd] Kh0] Kh] Kw0] Kw].
  apply Nat.ltb_lt in Opos,Ipos,Kd0,Kh0,Kw0;apply Nat.leb_le in Kd,Kh,Kw.
  constructor;lia.
Qed.

Section Shape.
Variable s:oc_shape.
Hypothesis Shape:oc_shape_facts s.

Lemma oc_taps_positive : 0<oc_taps s.
Proof.
  unfold oc_taps;pose proof (ocs_kd _ Shape);pose proof (ocs_kh _ Shape);pose proof (ocs_kw _ Shape).
  apply Nat.mul_pos_pos;[apply Nat.mul_pos_pos|];lia.
Qed.
Lemma oc_plane_positive : 0<oc_plane s.
Proof.
  unfold oc_plane;pose proof (ocs_kd _ Shape);pose proof (ocs_kh _ Shape);pose proof (ocs_kw _ Shape).
  apply Nat.mul_pos_pos;[apply Nat.mul_pos_pos|];lia.
Qed.
Lemma oc_out_positive : 0<oc_out_d s /\ 0<oc_out_h s /\ 0<oc_out_w s.
Proof.
  unfold oc_out_d,oc_out_h,oc_out_w;pose proof (ocs_kd _ Shape);pose proof (ocs_kh _ Shape);pose proof (ocs_kw _ Shape);lia.
Qed.
Lemma oc_out_plane_positive : 0<oc_out_plane s.
Proof. unfold oc_out_plane;destruct oc_out_positive as [A [B C]];apply Nat.mul_pos_pos;[apply Nat.mul_pos_pos|];lia. Qed.
Lemma oc_terms_positive : 0<oc_terms s.
Proof. unfold oc_terms;pose proof oc_taps_positive;pose proof (ocs_ic _ Shape);apply Nat.mul_pos_pos;lia. Qed.
Lemma oc_out_plane_le_plane : oc_out_plane s<=oc_plane s.
Proof.
  unfold oc_out_plane,oc_plane,oc_out_d,oc_out_h,oc_out_w.
  pose proof (ocs_kd _ Shape);pose proof (ocs_kh _ Shape);pose proof (ocs_kw _ Shape).
  apply Nat.mul_le_mono;[apply Nat.mul_le_mono|];lia.
Qed.

(** Coordinates of a term and of a position are inside the kernel and output dims. *)
Lemma oc_term_ranges : forall k,k<oc_terms s ->
  oc_term_channel s k<oc_in_channels s /\ oc_term_kd s k<oc_kernel_d s /\ oc_term_kh s k<oc_kernel_h s /\
  oc_term_kw s k<oc_kernel_w s.
Proof.
  intros k K;pose proof oc_taps_positive as T;pose proof (ocs_kw _ Shape);pose proof (ocs_kh _ Shape);pose proof (ocs_kd _ Shape).
  unfold oc_term_channel,oc_term_kd,oc_term_kh,oc_term_kw,oc_terms,oc_taps in *.
  set (KD:=oc_kernel_d s) in *;set (KH:=oc_kernel_h s) in *;set (KW:=oc_kernel_w s) in *.
  pose proof (Nat.mod_upper_bound k (KD*KH*KW) ltac:(lia)) as Tap.
  split;[apply Nat.Div0.div_lt_upper_bound;lia|].
  split;[apply Nat.Div0.div_lt_upper_bound,Nat.Div0.div_lt_upper_bound;nia|].
  split;apply Nat.mod_upper_bound;lia.
Qed.
Lemma oc_pos_ranges : forall p,p<oc_out_plane s ->
  oc_pos_d s p<oc_out_d s /\ oc_pos_h s p<oc_out_h s /\ oc_pos_w s p<oc_out_w s.
Proof.
  intros p P;destruct oc_out_positive as [D0 [H0 W0]];unfold oc_pos_d,oc_pos_h,oc_pos_w,oc_out_plane in *.
  split;[apply Nat.Div0.div_lt_upper_bound;apply Nat.Div0.div_lt_upper_bound;nia|].
  split;apply Nat.mod_upper_bound;lia.
Qed.

(** The in-batch input index of a position and term is below [IC * PLANE]. *)
Lemma oc_input_index_batch : forall b p k,oc_input_index s b p k=b*(oc_in_channels s*oc_plane s)+oc_input_index s 0 p k.
Proof. intros;unfold oc_input_index;nia. Qed.
Lemma oc_input_index_bound : forall p k,p<oc_out_plane s -> k<oc_terms s -> oc_input_index s 0 p k<oc_in_channels s*oc_plane s.
Proof.
  intros p k P K;destruct (oc_term_ranges k K) as [Ic [Kd [Kh Kw]]];destruct (oc_pos_ranges p P) as [Pd [Ph Pw]].
  unfold oc_input_index,oc_plane,oc_out_d,oc_out_h,oc_out_w in *.
  set (D:=oc_depth s) in *;set (H:=oc_height s) in *;set (W:=oc_width s) in *.
  assert (A:oc_pos_d s p+oc_term_kd s k<D) by (pose proof (ocs_kd _ Shape);lia).
  assert (B:oc_pos_h s p+oc_term_kh s k<H) by (pose proof (ocs_kh _ Shape);lia).
  assert (C:oc_pos_w s p+oc_term_kw s k<W) by (pose proof (ocs_kw _ Shape);lia).
  set (a:=oc_pos_d s p+oc_term_kd s k) in *;set (bb:=oc_pos_h s p+oc_term_kh s k) in *;set (c:=oc_pos_w s p+oc_term_kw s k) in *.
  assert (AH:a*H+bb<D*H) by (assert ((a+1)*H<=D*H) by (apply Nat.mul_le_mono_r;lia);nia).
  assert ((a*H+bb)*W+c<D*H*W) by (assert ((a*H+bb+1)*W<=D*H*W) by (apply Nat.mul_le_mono_r;lia);nia).
  assert (oc_term_channel s k+1<=oc_in_channels s) by lia.
  nia.
Qed.
End Shape.

(** Shape facts of an accepted exact grouped phase convolution (#453): the ranges of its indices,
    and the sub-pixel fact on the phase term map of #442. A present term of an output is a term of
    the output's phase class ([xq_inside_phase_term]), so the chain over the class's terms is the
    declared chain over every term ([xq_phase_chain_source]). *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Arith.Arith Lia.
From Kcert.Spec.machine Require Import Tf32ConvContraction Tf32PhaseConvContraction OrderedPhaseConv.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseShape.
Open Scope nat_scope.

Record xq_shape_facts s : Prop := {
  xqs_groups:0<xq_groups s;
  xqs_ocg:0<xq_ocg s;
  xqs_icg:0<xq_icg s;
  xqs_d:tq_axis_facts (tq_depth (xq_group s)) (tq_kernel_d (xq_group s)) (tq_step_d (xq_group s))
    (tq_dilation_d (xq_group s)) (tq_out_d (xq_group s));
  xqs_h:tq_axis_facts (tq_height (xq_group s)) (tq_kernel_h (xq_group s)) (tq_step_h (xq_group s))
    (tq_dilation_h (xq_group s)) (tq_out_h (xq_group s));
  xqs_w:tq_axis_facts (tq_width (xq_group s)) (tq_kernel_w (xq_group s)) (tq_step_w (xq_group s))
    (tq_dilation_w (xq_group s)) (tq_out_w (xq_group s))}.
Lemma xq_shape_validb_facts : forall s,xq_shape_validb s=true -> xq_shape_facts s.
Proof.
  intros s Valid;unfold xq_shape_validb in Valid;repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[[[[G O] I] D] H] W].
  apply Nat.ltb_lt in G,O,I;constructor;try assumption;apply tq_axis_validb_facts;assumption.
Qed.

Section Shape.
Variable s:xq_shape.
Hypothesis Shape:xq_shape_facts s.

Lemma xq_taps_positive : 0<tq_taps (xq_group s).
Proof using Shape.
  unfold tq_taps;pose proof (tqx_kernel _ _ _ _ _ (xqs_d _ Shape));pose proof (tqx_kernel _ _ _ _ _ (xqs_h _ Shape)).
  pose proof (tqx_kernel _ _ _ _ _ (xqs_w _ Shape));apply Nat.mul_pos_pos;[apply Nat.mul_pos_pos|];lia.
Qed.
Lemma xq_plane_positive : 0<tq_plane (xq_group s).
Proof using Shape.
  unfold tq_plane;pose proof (tqx_extent _ _ _ _ _ (xqs_d _ Shape));pose proof (tqx_extent _ _ _ _ _ (xqs_h _ Shape)).
  pose proof (tqx_extent _ _ _ _ _ (xqs_w _ Shape));apply Nat.mul_pos_pos;[apply Nat.mul_pos_pos|];lia.
Qed.
Lemma xq_out_plane_positive : 0<tq_out_plane (xq_group s).
Proof using Shape.
  unfold tq_out_plane;pose proof (tqx_out _ _ _ _ _ (xqs_d _ Shape));pose proof (tqx_out _ _ _ _ _ (xqs_h _ Shape)).
  pose proof (tqx_out _ _ _ _ _ (xqs_w _ Shape));apply Nat.mul_pos_pos;[apply Nat.mul_pos_pos|];lia.
Qed.
Lemma xq_terms_positive : 0<tq_terms (xq_group s).
Proof using Shape.
  unfold tq_terms;pose proof xq_taps_positive;pose proof (xqs_icg _ Shape);unfold xq_icg in *;
    apply Nat.mul_pos_pos;lia.
Qed.
Lemma xq_oc_positive : 0<xq_oc s.
Proof using Shape. unfold xq_oc;pose proof (xqs_groups _ Shape);pose proof (xqs_ocg _ Shape);nia. Qed.

Lemma xq_term_ranges : forall k,k<tq_terms (xq_group s) ->
  tq_term_channel (xq_group s) k<tq_in_channels (xq_group s) /\ tq_term_kd (xq_group s) k<tq_kernel_d (xq_group s) /\ tq_term_kh (xq_group s) k<tq_kernel_h (xq_group s) /\
  tq_term_kw (xq_group s) k<tq_kernel_w (xq_group s).
Proof using Shape.
  intros k K;pose proof xq_taps_positive as T.
  pose proof (tqx_kernel _ _ _ _ _ (xqs_d _ Shape)) as Kd;pose proof (tqx_kernel _ _ _ _ _ (xqs_h _ Shape)) as Kh.
  pose proof (tqx_kernel _ _ _ _ _ (xqs_w _ Shape)) as Kw.
  unfold tq_term_channel,tq_term_kd,tq_term_kh,tq_term_kw,tq_terms,tq_taps in *.
  set (KD:=tq_kernel_d (xq_group s)) in *;set (KH:=tq_kernel_h (xq_group s)) in *;set (KW:=tq_kernel_w (xq_group s)) in *.
  pose proof (Nat.mod_upper_bound k (KD*KH*KW) ltac:(lia)) as Tap.
  split;[apply Nat.Div0.div_lt_upper_bound;lia|].
  split;[apply Nat.Div0.div_lt_upper_bound,Nat.Div0.div_lt_upper_bound;nia|].
  split;apply Nat.mod_upper_bound;lia.
Qed.
Lemma xq_pos_ranges : forall p,p<tq_out_plane (xq_group s) ->
  tq_pos_d (xq_group s) p<tq_out_d (xq_group s) /\ tq_pos_h (xq_group s) p<tq_out_h (xq_group s) /\ tq_pos_w (xq_group s) p<tq_out_w (xq_group s).
Proof using Shape.
  intros p P;pose proof (tqx_out _ _ _ _ _ (xqs_d _ Shape));pose proof (tqx_out _ _ _ _ _ (xqs_h _ Shape)).
  pose proof (tqx_out _ _ _ _ _ (xqs_w _ Shape)).
  unfold tq_pos_d,tq_pos_h,tq_pos_w,tq_out_plane in *.
  split;[apply Nat.Div0.div_lt_upper_bound;apply Nat.Div0.div_lt_upper_bound;nia|].
  split;apply Nat.mod_upper_bound;lia.
Qed.
Lemma xq_input_index_bound : forall p k,k<tq_terms (xq_group s) -> tq_insideb (xq_group s) p k=true ->
  tq_input_index (xq_group s) 0 p k<tq_in_channels (xq_group s)*tq_plane (xq_group s).
Proof using Shape.
  intros p k K I;destruct (xq_term_ranges k K) as [Ic _].
  unfold tq_insideb in I;repeat rewrite Bool.andb_true_iff in I;destruct I as [[A B] C].
  pose proof (xqs_d _ Shape) as Ad;pose proof (xqs_h _ Shape) as Ah;pose proof (xqs_w _ Shape) as Aw.
  assert (Cd:=tq_axis_coord_bound _ _ _ _ (tqx_step _ _ _ _ _ Ad) (tqx_extent _ _ _ _ _ Ad) A).
  assert (Ch:=tq_axis_coord_bound _ _ _ _ (tqx_step _ _ _ _ _ Ah) (tqx_extent _ _ _ _ _ Ah) B).
  assert (Cw:=tq_axis_coord_bound _ _ _ _ (tqx_step _ _ _ _ _ Aw) (tqx_extent _ _ _ _ _ Aw) C).
  unfold tq_input_index,tq_input_at,tq_plane.
  set (cd:=tq_axis_coord (tq_pad_d (xq_group s)) (tq_step_d (xq_group s)) (tq_spread_d (xq_group s) p k)) in *.
  set (ch:=tq_axis_coord (tq_pad_h (xq_group s)) (tq_step_h (xq_group s)) (tq_spread_h (xq_group s) p k)) in *.
  set (cw:=tq_axis_coord (tq_pad_w (xq_group s)) (tq_step_w (xq_group s)) (tq_spread_w (xq_group s) p k)) in *.
  set (D:=tq_depth (xq_group s)) in *;set (H:=tq_height (xq_group s)) in *;set (W:=tq_width (xq_group s)) in *.
  assert (AH:cd*H+ch<D*H) by (assert ((cd+1)*H<=D*H) by (apply Nat.mul_le_mono_r;lia);nia).
  assert ((cd*H+ch)*W+cw<D*H*W) by (assert ((cd*H+ch+1)*W<=D*H*W) by (apply Nat.mul_le_mono_r;lia);nia).
  assert (tq_term_channel (xq_group s) k+1<=tq_in_channels (xq_group s)) by lia.
  nia.
Qed.

(** ** Phase classes *)
Lemma xq_pos_phase_residues : forall p,
  xq_pos_phase s p<tq_phases (xq_group s) /\ tq_phase_rd (xq_group s) (xq_pos_phase s p)=tq_pos_d (xq_group s) p mod tq_step_d (xq_group s) /\
  tq_phase_rh (xq_group s) (xq_pos_phase s p)=tq_pos_h (xq_group s) p mod tq_step_h (xq_group s) /\ tq_phase_rw (xq_group s) (xq_pos_phase s p)=tq_pos_w (xq_group s) p mod tq_step_w (xq_group s).
Proof using Shape.
  intros p.
  pose proof (tqx_step _ _ _ _ _ (xqs_d _ Shape)) as Sd;pose proof (tqx_step _ _ _ _ _ (xqs_h _ Shape)) as Sh;
    pose proof (tqx_step _ _ _ _ _ (xqs_w _ Shape)) as Sw.
  set (rd:=tq_pos_d (xq_group s) p mod tq_step_d (xq_group s));set (rh:=tq_pos_h (xq_group s) p mod tq_step_h (xq_group s));set (rw:=tq_pos_w (xq_group s) p mod tq_step_w (xq_group s)).
  assert (Rd:rd<tq_step_d (xq_group s)) by (apply Nat.mod_upper_bound;lia).
  assert (Rh:rh<tq_step_h (xq_group s)) by (apply Nat.mod_upper_bound;lia).
  assert (Rw:rw<tq_step_w (xq_group s)) by (apply Nat.mod_upper_bound;lia).
  assert (Ph:xq_pos_phase s p=(rd*tq_step_h (xq_group s)+rh)*tq_step_w (xq_group s)+rw) by reflexivity.
  rewrite Ph;unfold tq_phases,tq_phase_rd,tq_phase_rh,tq_phase_rw.
  rewrite (tc_div_eq ((rd*tq_step_h (xq_group s)+rh)*tq_step_w (xq_group s)+rw) (tq_step_w (xq_group s)) (rd*tq_step_h (xq_group s)+rh) rw) by lia.
  rewrite (tc_mod_eq ((rd*tq_step_h (xq_group s)+rh)*tq_step_w (xq_group s)+rw) (tq_step_w (xq_group s)) (rd*tq_step_h (xq_group s)+rh) rw) by lia.
  rewrite (tc_div_eq (rd*tq_step_h (xq_group s)+rh) (tq_step_h (xq_group s)) rd rh) by lia.
  rewrite (tc_mod_eq (rd*tq_step_h (xq_group s)+rh) (tq_step_h (xq_group s)) rd rh) by lia.
  split;[|tauto].
  assert ((rd*tq_step_h (xq_group s)+rh+1)*tq_step_w (xq_group s)<=tq_step_d (xq_group s)*tq_step_h (xq_group s)*tq_step_w (xq_group s));[|nia].
  apply Nat.mul_le_mono_r;nia.
Qed.
(** A present term of an output is a term of the output's phase class (the phase term map of #442). *)
Lemma xq_inside_phase_term : forall p k,tq_insideb (xq_group s) p k=true -> tq_phase_termb (xq_group s) (xq_pos_phase s p) k=true.
Proof using Shape.
  intros p k Inside;unfold tq_insideb in Inside;repeat rewrite Bool.andb_true_iff in Inside;destruct Inside as [[Id Ih] Iw].
  destruct (xq_pos_phase_residues p) as [_ [Rd [Rh Rw]]].
  unfold tq_phase_termb;rewrite Rd,Rh,Rw.
  unfold tq_spread_d,tq_spread_h,tq_spread_w in *.
  rewrite (tq_axis_inb_phase _ _ _ _ _ _ (tqx_step _ _ _ _ _ (xqs_d _ Shape)) Id).
  rewrite (tq_axis_inb_phase _ _ _ _ _ _ (tqx_step _ _ _ _ _ (xqs_h _ Shape)) Ih).
  rewrite (tq_axis_inb_phase _ _ _ _ _ _ (tqx_step _ _ _ _ _ (xqs_w _ Shape)) Iw).
  reflexivity.
Qed.
End Shape.

(** A fold over a filtered list is the fold over the list when every dropped element is a no-op. *)
Lemma xq_fold_filter : forall (A:Type) (f:A->nat->A) (keep:nat->bool) l a,
  (forall a k,In k l -> keep k=false -> f a k=a) -> fold_left f (filter keep l) a=fold_left f l a.
Proof.
  intros A f keep l;induction l as [|k l IH];intros a Skip;[reflexivity|].
  cbn [filter fold_left];destruct (keep k) eqn:Keep;cbn [fold_left].
  - apply IH;intros;apply Skip;[right|];assumption.
  - rewrite (Skip a k (or_introl eq_refl) Keep);apply IH;intros;apply Skip;[right|];assumption.
Qed.

(** The kernel's chain over the output's phase class is the declared chain over every term:
    a term outside the class is absent, and the source skips it. *)
Theorem xq_phase_chain_source : forall s W X r p,xq_shape_facts s ->
  xq_phase_chain s W X r p=xq_chain s W X r p.
Proof.
  intros s W X r p Shape;unfold xq_phase_chain,xq_chain,tq_phase_terms.
  apply xq_fold_filter;intros a k _ Out.
  unfold xq_step;destruct (tq_insideb (xq_group s) p k) eqn:Inside;[|reflexivity].
  rewrite (xq_inside_phase_term s Shape p k Inside) in Out;discriminate.
Qed.

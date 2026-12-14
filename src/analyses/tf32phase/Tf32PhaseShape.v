(** Shape facts of an accepted TF32 phase convolution (#442): the ranges of its indices, and the
    sub-pixel facts: a present term of an output lies in the term list of the output's phase. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Arith.Arith Lia.
From Kcert.Spec.machine Require Import Tf32ConvContraction Tf32PhaseConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout.
Open Scope nat_scope.

Record tq_axis_facts extent kernel step dilation out : Prop := {
  tqx_extent:0<extent;
  tqx_kernel:0<kernel;
  tqx_step:0<step;
  tqx_dilation:0<dilation;
  tqx_out:0<out}.
Record tq_shape_facts s : Prop := {
  tqs_oc16:tq_out_channels s mod 16=0;
  tqs_oc:0<tq_out_channels s<=128;
  tqs_ic:0<tq_in_channels s;
  tqs_d:tq_axis_facts (tq_depth s) (tq_kernel_d s) (tq_step_d s) (tq_dilation_d s) (tq_out_d s);
  tqs_h:tq_axis_facts (tq_height s) (tq_kernel_h s) (tq_step_h s) (tq_dilation_h s) (tq_out_h s);
  tqs_w:tq_axis_facts (tq_width s) (tq_kernel_w s) (tq_step_w s) (tq_dilation_w s) (tq_out_w s);
  tqs_terms:tq_terms s<=4096}.
Lemma tq_axis_validb_facts : forall extent kernel step dilation out,
  tq_axis_validb extent kernel step dilation out=true -> tq_axis_facts extent kernel step dilation out.
Proof.
  intros extent kernel step dilation out Valid;unfold tq_axis_validb in Valid;repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[[[E K] S] D] O];apply Nat.ltb_lt in E,K,S,D,O;constructor;assumption.
Qed.
Lemma tq_shape_validb_facts : forall s,tq_shape_validb s=true -> tq_shape_facts s.
Proof.
  intros s Valid;unfold tq_shape_validb in Valid;repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[[[[[[[O16 Opos] Omax] Ipos] D] H] W] _] Terms].
  apply Nat.eqb_eq in O16;apply Nat.ltb_lt in Opos,Ipos;apply Nat.leb_le in Omax,Terms.
  constructor;try lia;apply tq_axis_validb_facts;assumption.
Qed.

Lemma tq_axis_inb_spec : forall pad step extent v,0<step ->
  tq_axis_inb pad step extent v=true <-> pad<=v<=pad+step*(extent-1) /\ (v-pad) mod step=0.
Proof.
  intros pad step extent v S;unfold tq_axis_inb;rewrite !Bool.andb_true_iff,!Nat.leb_le,Nat.eqb_eq;tauto.
Qed.
(** The input coordinate of a present term is below the extent. *)
Lemma tq_axis_coord_bound : forall pad step extent v,0<step -> 0<extent -> tq_axis_inb pad step extent v=true ->
  tq_axis_coord pad step v<extent.
Proof.
  intros pad step extent v S E In;apply tq_axis_inb_spec in In as [[Lo Hi] _];[|exact S].
  unfold tq_axis_coord;apply Nat.Div0.div_lt_upper_bound;nia.
Qed.
(** A present term of an output of phase [o mod step] satisfies the phase test of its tap. *)
Lemma tq_axis_inb_phase : forall pad step dilation extent o k,0<step ->
  tq_axis_inb pad step extent (o+k*dilation)=true -> tq_tap_phaseb pad step dilation (o mod step) k=true.
Proof.
  intros pad step dilation extent o k S In;apply tq_axis_inb_spec in In as [[Lo _] M];[|exact S].
  unfold tq_tap_phaseb;apply Nat.eqb_eq.
  rewrite Nat.Div0.add_mod_idemp_l.
  replace (o+k*dilation) with ((o+k*dilation-pad)+pad) by lia.
  rewrite Nat.Div0.add_mod,M,Nat.add_0_l,Nat.Div0.mod_mod;reflexivity.
Qed.

Section Shape.
Variable s:tq_shape.
Hypothesis Shape:tq_shape_facts s.

Lemma tq_taps_positive : 0<tq_taps s.
Proof using Shape.
  unfold tq_taps;pose proof (tqx_kernel _ _ _ _ _ (tqs_d _ Shape));pose proof (tqx_kernel _ _ _ _ _ (tqs_h _ Shape)).
  pose proof (tqx_kernel _ _ _ _ _ (tqs_w _ Shape));apply Nat.mul_pos_pos;[apply Nat.mul_pos_pos|];lia.
Qed.
Lemma tq_plane_positive : 0<tq_plane s.
Proof using Shape.
  unfold tq_plane;pose proof (tqx_extent _ _ _ _ _ (tqs_d _ Shape));pose proof (tqx_extent _ _ _ _ _ (tqs_h _ Shape)).
  pose proof (tqx_extent _ _ _ _ _ (tqs_w _ Shape));apply Nat.mul_pos_pos;[apply Nat.mul_pos_pos|];lia.
Qed.
Lemma tq_out_plane_positive : 0<tq_out_plane s.
Proof using Shape.
  unfold tq_out_plane;pose proof (tqx_out _ _ _ _ _ (tqs_d _ Shape));pose proof (tqx_out _ _ _ _ _ (tqs_h _ Shape)).
  pose proof (tqx_out _ _ _ _ _ (tqs_w _ Shape));apply Nat.mul_pos_pos;[apply Nat.mul_pos_pos|];lia.
Qed.
Lemma tq_terms_positive : 0<tq_terms s.
Proof using Shape. unfold tq_terms;pose proof tq_taps_positive;pose proof (tqs_ic _ Shape);apply Nat.mul_pos_pos;lia. Qed.

Lemma tq_term_ranges : forall k,k<tq_terms s ->
  tq_term_channel s k<tq_in_channels s /\ tq_term_kd s k<tq_kernel_d s /\ tq_term_kh s k<tq_kernel_h s /\
  tq_term_kw s k<tq_kernel_w s.
Proof using Shape.
  intros k K;pose proof tq_taps_positive as T.
  pose proof (tqx_kernel _ _ _ _ _ (tqs_d _ Shape)) as Kd;pose proof (tqx_kernel _ _ _ _ _ (tqs_h _ Shape)) as Kh.
  pose proof (tqx_kernel _ _ _ _ _ (tqs_w _ Shape)) as Kw.
  unfold tq_term_channel,tq_term_kd,tq_term_kh,tq_term_kw,tq_terms,tq_taps in *.
  set (KD:=tq_kernel_d s) in *;set (KH:=tq_kernel_h s) in *;set (KW:=tq_kernel_w s) in *.
  pose proof (Nat.mod_upper_bound k (KD*KH*KW) ltac:(lia)) as Tap.
  split;[apply Nat.Div0.div_lt_upper_bound;lia|].
  split;[apply Nat.Div0.div_lt_upper_bound,Nat.Div0.div_lt_upper_bound;nia|].
  split;apply Nat.mod_upper_bound;lia.
Qed.
Lemma tq_pos_ranges : forall p,p<tq_out_plane s ->
  tq_pos_d s p<tq_out_d s /\ tq_pos_h s p<tq_out_h s /\ tq_pos_w s p<tq_out_w s.
Proof using Shape.
  intros p P;pose proof (tqx_out _ _ _ _ _ (tqs_d _ Shape));pose proof (tqx_out _ _ _ _ _ (tqs_h _ Shape)).
  pose proof (tqx_out _ _ _ _ _ (tqs_w _ Shape)).
  unfold tq_pos_d,tq_pos_h,tq_pos_w,tq_out_plane in *.
  split;[apply Nat.Div0.div_lt_upper_bound;apply Nat.Div0.div_lt_upper_bound;nia|].
  split;apply Nat.mod_upper_bound;lia.
Qed.

Lemma tq_insideb_axes : forall p k,tq_insideb s p k=true ->
  tq_axis_inb (tq_pad_d s) (tq_step_d s) (tq_depth s) (tq_spread_d s p k)=true /\
  tq_axis_inb (tq_pad_h s) (tq_step_h s) (tq_height s) (tq_spread_h s p k)=true /\
  tq_axis_inb (tq_pad_w s) (tq_step_w s) (tq_width s) (tq_spread_w s p k)=true.
Proof using Shape. intros p k I;unfold tq_insideb in I;repeat rewrite Bool.andb_true_iff in I;tauto. Qed.
Lemma tq_input_at_batch : forall b ic cd ch cw,tq_input_at s b ic cd ch cw=b*(tq_in_channels s*tq_plane s)+tq_input_at s 0 ic cd ch cw.
Proof using Shape. intros;unfold tq_input_at;nia. Qed.
Lemma tq_input_index_batch : forall b p k,tq_input_index s b p k=b*(tq_in_channels s*tq_plane s)+tq_input_index s 0 p k.
Proof using Shape. intros;unfold tq_input_index;apply tq_input_at_batch. Qed.
Lemma tq_input_at_bound : forall ic cd ch cw,ic<tq_in_channels s -> cd<tq_depth s -> ch<tq_height s -> cw<tq_width s ->
  tq_input_at s 0 ic cd ch cw<tq_in_channels s*tq_plane s.
Proof using Shape.
  intros ic cd ch cw Ic Cd Ch Cw;unfold tq_input_at,tq_plane.
  set (D:=tq_depth s) in *;set (H:=tq_height s) in *;set (W:=tq_width s) in *.
  assert (AH:cd*H+ch<D*H) by (assert ((cd+1)*H<=D*H) by (apply Nat.mul_le_mono_r;lia);nia).
  assert ((cd*H+ch)*W+cw<D*H*W) by (assert ((cd*H+ch+1)*W<=D*H*W) by (apply Nat.mul_le_mono_r;lia);nia).
  assert (ic+1<=tq_in_channels s) by lia.
  nia.
Qed.
Lemma tq_input_index_bound : forall p k,k<tq_terms s -> tq_insideb s p k=true ->
  tq_input_index s 0 p k<tq_in_channels s*tq_plane s.
Proof using Shape.
  intros p k K I;destruct (tq_term_ranges k K) as [Ic _];destruct (tq_insideb_axes p k I) as [A [B C]].
  unfold tq_input_index;apply tq_input_at_bound;[exact Ic| | |];apply tq_axis_coord_bound;
    (exact (tqx_step _ _ _ _ _ (tqs_d _ Shape))||exact (tqx_step _ _ _ _ _ (tqs_h _ Shape))||
     exact (tqx_step _ _ _ _ _ (tqs_w _ Shape))||exact (tqx_extent _ _ _ _ _ (tqs_d _ Shape))||
     exact (tqx_extent _ _ _ _ _ (tqs_h _ Shape))||exact (tqx_extent _ _ _ _ _ (tqs_w _ Shape))||assumption).
Qed.
(** Every weight index of a channel and term is below [OC * K]. *)
Lemma tq_weight_index_bound : forall oc k,oc<tq_out_channels s -> k<tq_terms s ->
  tq_weight_index s oc k<tq_out_channels s*tq_terms s.
Proof using Shape.
  intros oc k O K;unfold tq_weight_index.
  destruct (tq_term_ranges k K) as [Ic _];pose proof tq_taps_positive as T.
  pose proof (Nat.mod_upper_bound k (tq_taps s) ltac:(lia)) as M.
  unfold tq_terms in *.
  set (q:=tq_term_channel s k) in *;set (X:=q*tq_out_channels s+oc).
  assert (R:X+1<=tq_out_channels s*tq_in_channels s).
  { assert ((q+1)*tq_out_channels s<=tq_in_channels s*tq_out_channels s) by (apply Nat.mul_le_mono_r;lia).
    unfold X;nia. }
  assert ((X+1)*tq_taps s<=tq_out_channels s*tq_in_channels s*tq_taps s) by (apply Nat.mul_le_mono_r;exact R).
  assert (E:(X+1)*tq_taps s=X*tq_taps s+tq_taps s) by ring.
  assert (F:tq_out_channels s*(tq_in_channels s*tq_taps s)=tq_out_channels s*tq_in_channels s*tq_taps s) by ring.
  lia.
Qed.

(** ** Phase classes *)
(** The phase class of an output position: its residues [o mod step] (depth outer). *)
Definition tq_pos_phase p :=
  ((tq_pos_d s p mod tq_step_d s)*tq_step_h s+tq_pos_h s p mod tq_step_h s)*tq_step_w s+tq_pos_w s p mod tq_step_w s.
Lemma tq_phase_residues : forall rd rh rw,rd<tq_step_d s -> rh<tq_step_h s -> rw<tq_step_w s ->
  let ph:=(rd*tq_step_h s+rh)*tq_step_w s+rw in
  ph<tq_phases s /\ tq_phase_rd s ph=rd /\ tq_phase_rh s ph=rh /\ tq_phase_rw s ph=rw.
Proof using Shape.
  intros rd rh rw Rd Rh Rw ph.
  unfold tq_phases,tq_phase_rd,tq_phase_rh,tq_phase_rw,ph.
  rewrite (tc_div_eq ((rd*tq_step_h s+rh)*tq_step_w s+rw) (tq_step_w s) (rd*tq_step_h s+rh) rw) by lia.
  rewrite (tc_mod_eq ((rd*tq_step_h s+rh)*tq_step_w s+rw) (tq_step_w s) (rd*tq_step_h s+rh) rw) by lia.
  rewrite (tc_div_eq (rd*tq_step_h s+rh) (tq_step_h s) rd rh) by lia.
  rewrite (tc_mod_eq (rd*tq_step_h s+rh) (tq_step_h s) rd rh) by lia.
  split;[|tauto].
  assert ((rd*tq_step_h s+rh+1)*tq_step_w s<=tq_step_d s*tq_step_h s*tq_step_w s);[|nia].
  apply Nat.mul_le_mono_r;nia.
Qed.
Lemma tq_pos_phase_residues : forall p,
  tq_pos_phase p<tq_phases s /\ tq_phase_rd s (tq_pos_phase p)=tq_pos_d s p mod tq_step_d s /\
  tq_phase_rh s (tq_pos_phase p)=tq_pos_h s p mod tq_step_h s /\ tq_phase_rw s (tq_pos_phase p)=tq_pos_w s p mod tq_step_w s.
Proof using Shape.
  intros p;apply tq_phase_residues;apply Nat.mod_upper_bound;
    [pose proof (tqx_step _ _ _ _ _ (tqs_d _ Shape))|pose proof (tqx_step _ _ _ _ _ (tqs_h _ Shape))|
     pose proof (tqx_step _ _ _ _ _ (tqs_w _ Shape))];lia.
Qed.
(** A present term of an output is a term of the output's phase class. *)
Lemma tq_inside_phase_term : forall p k,tq_insideb s p k=true -> tq_phase_termb s (tq_pos_phase p) k=true.
Proof using Shape.
  intros p k Inside;destruct (tq_insideb_axes p k Inside) as [Id [Ih Iw]].
  destruct (tq_pos_phase_residues p) as [_ [Rd [Rh Rw]]].
  unfold tq_phase_termb;rewrite Rd,Rh,Rw.
  unfold tq_spread_d,tq_spread_h,tq_spread_w in *.
  rewrite (tq_axis_inb_phase _ _ _ _ _ _ (tqx_step _ _ _ _ _ (tqs_d _ Shape)) Id).
  rewrite (tq_axis_inb_phase _ _ _ _ _ _ (tqx_step _ _ _ _ _ (tqs_h _ Shape)) Ih).
  rewrite (tq_axis_inb_phase _ _ _ _ _ _ (tqx_step _ _ _ _ _ (tqs_w _ Shape)) Iw).
  reflexivity.
Qed.
End Shape.

(** The phase term list: members are below [K] and satisfy the phase test, in increasing order. *)
Lemma tq_phase_term_member : forall s ph j,j<tq_phase_count s ph ->
  tq_phase_term s ph j<tq_terms s /\ tq_phase_termb s ph (tq_phase_term s ph j)=true.
Proof.
  intros s ph j J;unfold tq_phase_term,tq_phase_count,tq_phase_terms in *.
  pose proof (nth_In (filter (tq_phase_termb s ph) (seq 0 (tq_terms s))) 0 J) as Member.
  apply filter_In in Member as [Member Keep];apply in_seq in Member;split;[lia|exact Keep].
Qed.
Lemma tq_phase_count_le : forall s ph,tq_phase_count s ph<=tq_terms s.
Proof.
  intros s ph;unfold tq_phase_count,tq_phase_terms;rewrite <-(length_seq (tq_terms s) 0) at 2;apply filter_length_le.
Qed.

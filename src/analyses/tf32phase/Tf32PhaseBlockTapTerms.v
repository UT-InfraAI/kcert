(** * Term order of the block-tap TF32 phase machine (spec/machine/Tf32PhaseBlockTapContraction.v).
    The instruction steps of an output of phase [ph] read the indices [j < 8*tb_steps s ph], index [j]
    being term [tb_term s ph j]: channel block outer, the phase's taps inner. These are exactly the
    terms of the phase class ([tq_phase_terms]), each once, and an output takes the same number of
    instructions as in the source-order phase machine.

    Final theorems:
    - [tb_terms_perm : forall s ph, tb_shape_validb s=true ->
         Permutation (map (tb_term s ph) (seq 0 (8*tb_steps s ph))) (tq_phase_terms s ph)]
    - [tb_count_eq : forall s ph, tb_shape_validb s=true -> tq_phase_count s ph=8*tb_steps s ph]
      (so no padding: the phase's terms fill the [8*tq_phase_steps] indices exactly)
    - [tb_steps_eq : forall s ph, tb_shape_validb s=true -> tb_steps s ph=tq_phase_steps s ph]
    - [tb_term_member : forall s ph j, tb_shape_validb s=true -> j<8*tb_steps s ph ->
         tb_term s ph j<tq_terms s /\ tq_phase_termb s ph (tb_term s ph j)=true]
    - [tb_term_zsum : forall s ph f, tb_shape_validb s=true ->
         zsum (8*tb_steps s ph) (fun j=>f (tb_term s ph j))=
         zsum (tq_terms s) (fun k=>if tq_phase_termb s ph k then f k else 0)]
    The permutation and the step count hold for every phase index [ph]; [ph < 8] is not needed. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction
  Tf32PhaseBlockTapContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaTerms.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseShape.
Import ListNotations.
Open Scope nat_scope.

(** ** Shape facts of an eligible block-tap shape *)
Record tb_shape_facts s : Prop := {
  tbs_valid:tq_shape_validb s=true;
  tbs_step_d:tq_step_d s=2; tbs_step_h:tq_step_h s=2; tbs_step_w:tq_step_w s=2;
  tbs_dilation_d:tq_dilation_d s=1; tbs_dilation_h:tq_dilation_h s=1; tbs_dilation_w:tq_dilation_w s=1;
  tbs_out_d:tq_out_d s=2*tq_depth s; tbs_out_h:tq_out_h s=2*tq_height s; tbs_out_w:tq_out_w s=2*tq_width s;
  tbs_ic8:tq_in_channels s=8*tb_kc s;
  tbs_oc64:tq_out_channels s=64*tb_ocb s;
  tbs_width16:tq_width s mod 16=0}.
Lemma tb_shape_validb_facts : forall s,tb_shape_validb s=true -> tb_shape_facts s.
Proof.
  intros s Valid;unfold tb_shape_validb in Valid.
  repeat match goal with H:_ && _=true |- _=>apply Bool.andb_true_iff in H;destruct H end.
  repeat match goal with H:Nat.eqb _ _=true |- _=>apply Nat.eqb_eq in H end.
  constructor;try assumption.
  - unfold tb_kc;pose proof (Nat.div_mod (tq_in_channels s) 8 ltac:(lia));lia.
  - unfold tb_ocb;pose proof (Nat.div_mod (tq_out_channels s) 64 ltac:(lia));lia.
Qed.

(** ** The phase test reads a term only through its tap *)
Lemma tq_phase_termb_tap : forall s ph k,tq_phase_termb s ph k=tq_phase_termb s ph (k mod tq_taps s).
Proof.
  intros s ph k;unfold tq_phase_termb,tq_term_kd,tq_term_kh,tq_term_kw;rewrite Nat.Div0.mod_mod;reflexivity.
Qed.

Lemma tb_taps_member : forall s ph u,In u (tb_taps s ph) <-> u<tq_taps s /\ tq_phase_termb s ph u=true.
Proof. intros s ph u;unfold tb_taps;rewrite filter_In,in_seq;split;intros [A B];(split;[lia|exact B]). Qed.
Lemma tb_taps_nodup : forall s ph,NoDup (tb_taps s ph).
Proof. intros;apply NoDup_filter,seq_NoDup. Qed.
Lemma tb_nth_tap : forall s ph i,i<tb_ntaps s ph ->
  nth i (tb_taps s ph) 0<tq_taps s /\ tq_phase_termb s ph (nth i (tb_taps s ph) 0)=true.
Proof. intros s ph i I;apply tb_taps_member,nth_In,I. Qed.

(** ** Coordinates of an index *)
Section Terms.
Variable s:tq_shape.
Variable ph:nat.
Hypothesis ShapeValid:tb_shape_validb s=true.
Let Facts:=tb_shape_validb_facts s ShapeValid.
Let Shape:=tq_shape_validb_facts s (tbs_valid s Facts).
Let T:=tq_taps s.
Let N:=tb_ntaps s ph.
Let KC:=tb_kc s.

(** The channel and the tap of index [j]. *)
Definition tb_index_channel j := 8*((j/8)/N)+j mod 8.
Definition tb_index_tap j := nth ((j/8) mod N) (tb_taps s ph) 0.
Lemma tb_term_split : forall j,tb_term s ph j=tb_index_channel j*T+tb_index_tap j.
Proof. reflexivity. Qed.

Lemma tb_index_ranges : forall j,j<8*tb_steps s ph ->
  0<N /\ tb_index_channel j<tq_in_channels s /\ tb_index_tap j<T /\ tq_phase_termb s ph (tb_index_tap j)=true.
Proof.
  intros j J;unfold tb_steps in J;fold KC N in J.
  assert (N0:0<N) by (destruct N;lia).
  pose proof (tbs_ic8 s Facts) as Ic;fold KC in Ic.
  assert (St:j/8<KC*N) by (apply Nat.Div0.div_lt_upper_bound;lia).
  assert (Q:(j/8)/N<KC) by (apply Nat.Div0.div_lt_upper_bound;lia).
  pose proof (Nat.mod_upper_bound j 8 ltac:(lia)).
  destruct (tb_nth_tap s ph ((j/8) mod N) ltac:(apply Nat.mod_upper_bound;lia)) as [U P].
  split;[exact N0|split;[unfold tb_index_channel;lia|split;[exact U|exact P]]].
Qed.

Lemma tb_term_member : forall j,j<8*tb_steps s ph ->
  tb_term s ph j<tq_terms s /\ tq_phase_termb s ph (tb_term s ph j)=true.
Proof.
  intros j J;destruct (tb_index_ranges j J) as [_ [C [U P]]].
  rewrite tb_term_split;split;[unfold tq_terms;fold T;nia|].
  rewrite tq_phase_termb_tap;fold T.
  rewrite (tc_mod_eq (tb_index_channel j*T+tb_index_tap j) T (tb_index_channel j) (tb_index_tap j)) by lia;exact P.
Qed.

Lemma tb_term_injective : forall j1 j2,j1<8*tb_steps s ph -> j2<8*tb_steps s ph ->
  tb_term s ph j1=tb_term s ph j2 -> j1=j2.
Proof.
  intros j1 j2 J1 J2 Same;rewrite !tb_term_split in Same.
  destruct (tb_index_ranges j1 J1) as [N0 [C1 [U1 _]]];destruct (tb_index_ranges j2 J2) as [_ [C2 [U2 _]]].
  assert (Eu:tb_index_tap j1=tb_index_tap j2).
  { rewrite <-(tc_mod_eq (tb_index_channel j1*T+tb_index_tap j1) T (tb_index_channel j1) (tb_index_tap j1)) by lia.
    rewrite <-(tc_mod_eq (tb_index_channel j2*T+tb_index_tap j2) T (tb_index_channel j2) (tb_index_tap j2)) by lia.
    rewrite Same;reflexivity. }
  assert (Ec:tb_index_channel j1=tb_index_channel j2).
  { rewrite <-(tc_div_eq (tb_index_channel j1*T+tb_index_tap j1) T (tb_index_channel j1) (tb_index_tap j1)) by lia.
    rewrite <-(tc_div_eq (tb_index_channel j2*T+tb_index_tap j2) T (tb_index_channel j2) (tb_index_tap j2)) by lia.
    rewrite Same;reflexivity. }
  assert (Ei:(j1/8) mod N=(j2/8) mod N).
  { assert (LN:List.length (tb_taps s ph)=N) by reflexivity.
    apply (proj1 (NoDup_nth (tb_taps s ph) 0) (tb_taps_nodup s ph));
      [rewrite LN;apply Nat.mod_upper_bound;lia|rewrite LN;apply Nat.mod_upper_bound;lia|exact Eu]. }
  unfold tb_index_channel in Ec.
  pose proof (Nat.mod_upper_bound j1 8 ltac:(lia));pose proof (Nat.mod_upper_bound j2 8 ltac:(lia)).
  assert (Eq:(j1/8)/N=(j2/8)/N /\ j1 mod 8=j2 mod 8).
  { split;[rewrite <-(tc_div_eq (8*((j1/8)/N)+j1 mod 8) 8 ((j1/8)/N) (j1 mod 8)) by lia;
      rewrite <-(tc_div_eq (8*((j2/8)/N)+j2 mod 8) 8 ((j2/8)/N) (j2 mod 8)) by lia;rewrite Ec;reflexivity|].
    rewrite <-(tc_mod_eq (8*((j1/8)/N)+j1 mod 8) 8 ((j1/8)/N) (j1 mod 8)) by lia.
    rewrite <-(tc_mod_eq (8*((j2/8)/N)+j2 mod 8) 8 ((j2/8)/N) (j2 mod 8)) by lia;rewrite Ec;reflexivity. }
  pose proof (Nat.div_mod (j1/8) N ltac:(lia));pose proof (Nat.div_mod (j2/8) N ltac:(lia)).
  pose proof (Nat.div_mod j1 8 ltac:(lia));pose proof (Nat.div_mod j2 8 ltac:(lia)).
  destruct Eq as [Eq1 Eq2];assert (j1/8=j2/8) by lia;lia.
Qed.

Lemma tb_term_onto : forall k,k<tq_terms s -> tq_phase_termb s ph k=true ->
  exists j,j<8*tb_steps s ph /\ tb_term s ph j=k.
Proof.
  intros k K P.
  pose proof (tq_taps_positive s Shape) as T0;fold T in T0.
  pose proof (tbs_ic8 s Facts) as Ic;fold KC in Ic.
  set (c:=k/T);set (u:=k mod T).
  assert (Ek:k=c*T+u) by (unfold c,u;pose proof (Nat.div_mod k T ltac:(lia));lia).
  assert (Cl:c<tq_in_channels s) by (unfold c;apply Nat.Div0.div_lt_upper_bound;unfold tq_terms in K;fold T in K;lia).
  assert (Member:In u (tb_taps s ph)).
  { apply tb_taps_member;split;[apply Nat.mod_upper_bound;lia|].
    unfold u,T;rewrite <-tq_phase_termb_tap;exact P. }
  destruct (In_nth _ _ 0 Member) as [i [I Nth]];fold (tb_ntaps s ph) N in I.
  pose proof (Nat.mod_upper_bound c 8 ltac:(lia)).
  assert (Cq:c/8<KC) by (apply Nat.Div0.div_lt_upper_bound;lia).
  set (st:=(c/8)*N+i).
  exists (8*st+c mod 8);split.
  - unfold tb_steps;fold KC N.
    assert (st<KC*N) by (unfold st;assert ((c/8+1)*N<=KC*N) by (apply Nat.mul_le_mono_r;lia);nia).
    lia.
  - rewrite tb_term_split.
    assert (Ej:(8*st+c mod 8)/8=st /\ (8*st+c mod 8) mod 8=c mod 8)
      by (split;[apply (tc_div_eq _ _ st (c mod 8))|apply (tc_mod_eq _ _ st)];lia).
    assert (Es:st/N=c/8 /\ st mod N=i) by (unfold st;split;[apply (tc_div_eq _ _ _ i)|apply (tc_mod_eq _ _ (c/8))];lia).
    unfold tb_index_channel,tb_index_tap;rewrite (proj1 Ej),(proj2 Ej),(proj1 Es),(proj2 Es),Nth.
    pose proof (Nat.div_mod c 8 ltac:(lia));lia.
Qed.

(** ** The block-tap order is a permutation of the phase's terms *)
Theorem tb_terms_perm : Permutation (map (tb_term s ph) (seq 0 (8*tb_steps s ph))) (tq_phase_terms s ph).
Proof.
  apply NoDup_Permutation.
  - apply NoDup_map_NoDup_ForallPairs;[|apply seq_NoDup].
    intros j1 j2 J1 J2;apply in_seq in J1,J2;apply tb_term_injective;lia.
  - apply NoDup_filter,seq_NoDup.
  - intros k;unfold tq_phase_terms;rewrite filter_In,in_seq,in_map_iff;split.
    + intros [j [<- J]];apply in_seq in J;destruct (tb_term_member j ltac:(lia)) as [K P];split;[lia|exact P].
    + intros [[_ K] P];destruct (tb_term_onto k ltac:(lia) P) as [j [J E]];exists j;split;[exact E|apply in_seq;lia].
Qed.

(** ** Step count *)
Theorem tb_count_eq : tq_phase_count s ph=8*tb_steps s ph.
Proof.
  pose proof (Permutation_length tb_terms_perm) as L;rewrite length_map,length_seq in L.
  unfold tq_phase_count;lia.
Qed.
Theorem tb_steps_eq : tb_steps s ph=tq_phase_steps s ph.
Proof.
  unfold tq_phase_steps;rewrite tb_count_eq;symmetry;apply (tc_div_eq _ _ _ 7);lia.
Qed.

(** ** Sums over the block-tap indices *)
Lemma tb_list_sum_perm : forall (l1 l2:list Z),Permutation l1 l2 -> fold_right Z.add 0%Z l1=fold_right Z.add 0%Z l2.
Proof. intros l1 l2 P;induction P;cbn;lia. Qed.
Lemma tb_filter_sum : forall (keep:nat->bool) (f:nat->Z) n,
  fold_right Z.add 0%Z (map f (filter keep (seq 0 n)))=zsum n (fun k=>if keep k then f k else 0%Z).
Proof.
  intros keep f n;induction n as [|n IH];[reflexivity|].
  assert (G:forall l (a:Z),fold_right Z.add a l=(fold_right Z.add 0%Z l+a)%Z)
    by (induction l as [|y l IHl];intros;cbn;[lia|rewrite IHl;lia]).
  rewrite seq_S,filter_app,map_app,fold_right_app,zsum_succ,<-IH;cbn [filter].
  rewrite Nat.add_0_l;destruct (keep n);cbn [map fold_right];[rewrite G|];lia.
Qed.
Theorem tb_term_zsum : forall f:nat->Z,
  zsum (8*tb_steps s ph) (fun j=>f (tb_term s ph j))=zsum (tq_terms s) (fun k=>if tq_phase_termb s ph k then f k else 0%Z).
Proof.
  intros f;unfold zsum at 1.
  rewrite <-(map_map (tb_term s ph) f).
  rewrite (tb_list_sum_perm _ _ (Permutation_map f tb_terms_perm)).
  apply tb_filter_sum.
Qed.
End Terms.

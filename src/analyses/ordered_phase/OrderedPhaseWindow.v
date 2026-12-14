(** The integer window of the strict grouped phase-convolution source (#453): the TF32 phase
    window ([tq_zinside], [tq_zlocal] of Tf32PhaseWindow.v) over the group shape agrees with the
    machine model ([xq_zwindow_index]). The proof is the one of [tq_zwindow_index] from the
    strict template facts. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding RuntimeTypes StructuredIR.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction OrderedPhaseConv.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvIteration Tf32ConvWindow.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate Tf32PhaseFacts Tf32PhaseIteration Tf32PhaseShape Tf32PhaseWindow.
From Kcert.Analyses.ordered_phase Require Import OrderedPhaseShape OrderedPhaseTemplate OrderedPhaseFacts.
Import ListNotations.
Open Scope Z_scope.

(** For a position and a term in range, the window is the machine's: the flag is [tq_insideb], the
    offset stays in the group's input batch and is the input index of a present term. *)
Theorem xq_zwindow_index : forall syntax ids s (p k:nat),xq_source_facts syntax ids s ->
  let q:=xq_group s in let tq:=xqi_tq ids in
  (p<tq_out_plane q)%nat -> (k<tq_terms q)%nat ->
  tq_zinside syntax tq q (Z.of_nat p) (Z.of_nat k)=tq_insideb q p k /\
  0<=tq_zlocal syntax tq q (Z.of_nat p) (Z.of_nat k)<Z.of_nat (tq_in_channels q*tq_plane q) /\
  (tq_insideb q p k=true -> tq_zlocal syntax tq q (Z.of_nat p) (Z.of_nat k)=Z.of_nat (tq_input_index q 0 p k)).
Proof.
  intros syntax ids s p k Facts q tq P K.
  pose proof (xq_shape_validb_facts _ (xqf_shape _ _ _ Facts)) as Shape.
  pose proof (xq_taps_positive s Shape) as T0;fold q in T0.
  destruct (xqs_d _ Shape) as [Ed0 Kd0 Sd0 Dd0 Od0];destruct (xqs_h _ Shape) as [Eh0 Kh0 Sh0 Dh0 Oh0];
    destruct (xqs_w _ Shape) as [Ew0 Kw0 Sw0 Dw0 Ow0];fold q in Ed0,Kd0,Sd0,Dd0,Od0,Eh0,Kh0,Sh0,Dh0,Oh0,Ew0,Kw0,Sw0,Dw0,Ow0.
  destruct (xq_term_ranges s Shape k K) as [Ic [Kd [Kh Kw]]];destruct (xq_pos_ranges s Shape p P) as [Pd [Ph Pw]].
  fold q in Ic,Kd,Kh,Kw,Pd,Ph,Pw.
  assert (RowRange:(k/tq_taps q+1<=tq_in_channels q)%nat).
  { assert ((k/tq_taps q<tq_in_channels q)%nat) by (apply Nat.Div0.div_lt_upper_bound;unfold tq_terms in K;nia);lia. }
  pose proof (xqf_window _ _ _ Facts) as Window;fold q tq in Window.
  unfold tq_zlocal,tq_zcolumn,tq_zinside,tq_zflags,tq_insideb,tq_input_index,tq_input_at.
  unfold tq_spread_d,tq_spread_h,tq_spread_w,tq_term_channel.
  pose proof (xqf_dims _ _ _ Facts) as Dims;fold tq in Dims;destruct Dims as [One|[Two|Three]].
  - destruct (tq_window_flat1 _ _ _ One Window) as (_&D1&KD1&SD1&DD1&PD0&OD1&H1&KH1&SH1&DH1&PH0&OH1&CAw&_).
    destruct (tq_axis_shift_facts _ _ _ _ _ _ CAw) as [ShW WrW].
    unfold tq_zwindow;rewrite One;cbn [tq_zaxis_of flat_map app].
    repeat first [rewrite <-Nat2Z.inj_div|rewrite <-Nat2Z.inj_mod].
    assert (Taps:tq_taps q=tq_kernel_w q) by (unfold tq_taps;rewrite KD1,KH1;lia).
    assert (Pl:tq_plane q=tq_width q) by (unfold tq_plane;rewrite D1,H1;lia).
    assert (Pq:(p<tq_out_w q)%nat) by (unfold tq_out_plane in P;rewrite OD1,OH1 in P;lia).
    assert (Hpw:tq_pos_w q p=p) by (unfold tq_pos_w;apply Nat.mod_small,Pq).
    assert (Hph:tq_pos_h q p=0%nat) by (unfold tq_pos_h;rewrite OH1;apply Nat.mod_1_r).
    assert (Hpd:tq_pos_d q p=0%nat) by (unfold tq_pos_d;rewrite OH1,Nat.div_1_r,(Nat.div_small p) by exact Pq;reflexivity).
    assert (Kq:(k mod tq_taps q<tq_kernel_w q)%nat) by (rewrite <-Taps;apply Nat.mod_upper_bound;lia).
    assert (Hkw:tq_term_kw q k=(k mod tq_taps q)%nat) by (unfold tq_term_kw;apply Nat.mod_small,Kq).
    assert (Hkh:tq_term_kh q k=0%nat) by (unfold tq_term_kh;rewrite KH1;apply Nat.mod_1_r).
    assert (Hkd:tq_term_kd q k=0%nat) by (unfold tq_term_kd;rewrite KH1,Nat.div_1_r,(Nat.div_small (k mod tq_taps q)) by exact Kq;reflexivity).
    rewrite Hpw,Hph,Hpd,Hkw,Hkh,Hkd,PD0,PH0,SD1,SH1,D1,H1.
    destruct (tq_axis_link (tq_width q) (tq_step_w q) (tq_dilation_w q) (tq_pad_w q) _ p (k mod tq_taps q) Sw0 Ew0 ShW WrW) as [In [Range Index]].
    cbn [fold_left];rewrite In.
    assert (U:tq_axis_inb 0 1 1 (0+0*tq_dilation_d q)=true) by reflexivity.
    assert (U':tq_axis_inb 0 1 1 (0+0*tq_dilation_h q)=true) by reflexivity.
    rewrite U,U';cbn [andb].
    split;[reflexivity|split].
    + rewrite Pl;nia.
    + intros Inside;rewrite (Index Inside),Pl.
      rewrite (tq_unit_coord (tq_dilation_d q)),(tq_unit_coord (tq_dilation_h q));lia.
  - destruct (tq_window_flat2 _ _ _ Two Window) as (_&_&_&_&D1&KD1&SD1&DD1&PD0&OD1&CAh&CAw).
    destruct (tq_axis_shift_facts _ _ _ _ _ _ CAh) as [ShH WrH];destruct (tq_axis_shift_facts _ _ _ _ _ _ CAw) as [ShW WrW].
    unfold tq_zwindow;rewrite Two;cbn [tq_zaxis_of flat_map app].
    assert (Taps:tq_taps q=(tq_kernel_h q*tq_kernel_w q)%nat) by (unfold tq_taps;rewrite KD1;lia).
    assert (Pl:tq_plane q=(tq_height q*tq_width q)%nat) by (unfold tq_plane;rewrite D1;lia).
    assert (Pq:(p/tq_out_w q<tq_out_h q)%nat).
    { apply Nat.Div0.div_lt_upper_bound;unfold tq_out_plane in P;rewrite OD1 in P;nia. }
    assert (Kq:((k mod tq_taps q)/tq_kernel_w q<tq_kernel_h q)%nat).
    { apply Nat.Div0.div_lt_upper_bound;pose proof (Nat.mod_upper_bound k (tq_taps q) ltac:(lia));rewrite Taps in *;nia. }
    assert (Hph:tq_pos_h q p=(p/tq_out_w q)%nat) by (unfold tq_pos_h;apply Nat.mod_small,Pq).
    assert (Hpd:tq_pos_d q p=0%nat) by (unfold tq_pos_d;apply Nat.div_small,Pq).
    assert (Hkh:tq_term_kh q k=((k mod tq_taps q)/tq_kernel_w q)%nat) by (unfold tq_term_kh;apply Nat.mod_small,Kq).
    assert (Hkd:tq_term_kd q k=0%nat) by (unfold tq_term_kd;apply Nat.div_small,Kq).
    rewrite Hph,Hpd,Hkh,Hkd,PD0,SD1,D1.
    unfold tq_pos_w,tq_term_kw.
    repeat first [rewrite <-Nat2Z.inj_div|rewrite <-Nat2Z.inj_mod].
    destruct (tq_axis_link (tq_height q) (tq_step_h q) (tq_dilation_h q) (tq_pad_h q) _ (p/tq_out_w q) ((k mod tq_taps q)/tq_kernel_w q) Sh0 Eh0 ShH WrH) as [InH [RangeH IndexH]].
    destruct (tq_axis_link (tq_width q) (tq_step_w q) (tq_dilation_w q) (tq_pad_w q) _ (p mod tq_out_w q) ((k mod tq_taps q) mod tq_kernel_w q) Sw0 Ew0 ShW WrW)
      as [InW [RangeW IndexW]].
    cbn [fold_left].
    replace (((qz_inside _ && qz_aligned _) && qz_inside _) && qz_aligned _) with
      ((qz_inside (tq_zaxis_of syntax tq q 1 (Z.of_nat (p/tq_out_w q)) (Z.of_nat ((k mod tq_taps q)/tq_kernel_w q))) &&
        qz_aligned (tq_zaxis_of syntax tq q 1 (Z.of_nat (p/tq_out_w q)) (Z.of_nat ((k mod tq_taps q)/tq_kernel_w q)))) &&
       (qz_inside (tq_zaxis_of syntax tq q 2 (Z.of_nat (p mod tq_out_w q)) (Z.of_nat ((k mod tq_taps q) mod tq_kernel_w q))) &&
        qz_aligned (tq_zaxis_of syntax tq q 2 (Z.of_nat (p mod tq_out_w q)) (Z.of_nat ((k mod tq_taps q) mod tq_kernel_w q)))))
      by (rewrite !Bool.andb_assoc;reflexivity).
    cbn [tq_zaxis_of] in InH,InW,RangeH,RangeW,IndexH,IndexW|-*.
    rewrite InH,InW.
    assert (U:tq_axis_inb 0 1 1 (0+0*tq_dilation_d q)=true) by reflexivity.
    rewrite U;cbn [andb].
    split;[reflexivity|split].
    + rewrite Pl;nia.
    + intros Inside;apply Bool.andb_true_iff in Inside as [Ih Iw].
      rewrite (IndexH Ih),(IndexW Iw),Pl,(tq_unit_coord (tq_dilation_d q));lia.
  - destruct (tq_window_flat3 _ _ _ Three Window) as (_&_&_&_&_&_&_&CAd&CAh&CAw).
    destruct (tq_axis_shift_facts _ _ _ _ _ _ CAd) as [ShD WrD];destruct (tq_axis_shift_facts _ _ _ _ _ _ CAh) as [ShH WrH].
    destruct (tq_axis_shift_facts _ _ _ _ _ _ CAw) as [ShW WrW].
    unfold tq_zwindow;rewrite Three;cbn [tq_zaxis_of flat_map app].
    unfold tq_pos_d,tq_pos_h,tq_pos_w,tq_term_kd,tq_term_kh,tq_term_kw in *.
    repeat first [rewrite <-Nat2Z.inj_div|rewrite <-Nat2Z.inj_mod].
    destruct (tq_axis_link (tq_depth q) (tq_step_d q) (tq_dilation_d q) (tq_pad_d q) _ ((p/tq_out_w q)/tq_out_h q) (((k mod tq_taps q)/tq_kernel_w q)/tq_kernel_h q) Sd0 Ed0 ShD WrD) as [InD [RangeD IndexD]].
    destruct (tq_axis_link (tq_height q) (tq_step_h q) (tq_dilation_h q) (tq_pad_h q) _ ((p/tq_out_w q) mod tq_out_h q) (((k mod tq_taps q)/tq_kernel_w q) mod tq_kernel_h q) Sh0 Eh0 ShH WrH) as [InH [RangeH IndexH]].
    destruct (tq_axis_link (tq_width q) (tq_step_w q) (tq_dilation_w q) (tq_pad_w q) _ (p mod tq_out_w q) ((k mod tq_taps q) mod tq_kernel_w q) Sw0 Ew0 ShW WrW) as [InW [RangeW IndexW]].
    cbn [fold_left].
    match goal with |- context[((((?a && ?b) && ?c) && ?d) && ?e) && ?f] =>
      replace (((((a && b) && c) && d) && e) && f) with ((a && b) && (c && d) && (e && f)) by (rewrite !Bool.andb_assoc;reflexivity) end.
    rewrite InD,InH,InW.
    split;[reflexivity|split].
    + unfold tq_plane;rewrite !Nat2Z.inj_mul.
      apply tg_offset3_bound;lia.
    + intros Inside;apply Bool.andb_true_iff in Inside as [Inside Iw];apply Bool.andb_true_iff in Inside as [Id Ih].
      rewrite (IndexD Id),(IndexH Ih),(IndexW Iw);unfold tq_plane;lia.
Qed.

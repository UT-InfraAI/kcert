(** The integer window of the TF32 phase-convolution source (#442): for a position [j] and term [t],
    the coordinates the window decomposition computes, its inside flag (the conjunction of every
    axis' range and alignment flags) and in-batch offset, and their agreement with the machine
    model ([tq_zwindow_index]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvIteration Tf32ConvWindow.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate Tf32PhaseFacts Tf32PhaseIteration Tf32PhaseShape.
Import ListNotations.
Open Scope Z_scope.

(** The shift constant of an axis. *)
Definition tq_shift_of root (a:tq_axis_ids) : Z := match tg_root_index root (tqa_shift a) with Some v=>v | None=>0 end.

(** ** The integer window of position [j] and term [t] *)
Definition tq_zaxis_of syntax ids s (axis:nat) o k : tq_zaxis :=
  let root:=wf_root syntax in
  match axis with
  | O=>{|qz_o:=o;qz_k:=k;qz_dl:=Z.of_nat (tq_dilation_d s);qz_pad:=Z.of_nat (tq_pad_d s);qz_step:=Z.of_nat (tq_step_d s);
         qz_ext:=Z.of_nat (tq_depth s);qz_shift:=tq_shift_of root (tqi_axis_d ids)|}
  | S O=>{|qz_o:=o;qz_k:=k;qz_dl:=Z.of_nat (tq_dilation_h s);qz_pad:=Z.of_nat (tq_pad_h s);qz_step:=Z.of_nat (tq_step_h s);
         qz_ext:=Z.of_nat (tq_height s);qz_shift:=tq_shift_of root (tqi_axis_h ids)|}
  | _=>{|qz_o:=o;qz_k:=k;qz_dl:=Z.of_nat (tq_dilation_w s);qz_pad:=Z.of_nat (tq_pad_w s);qz_step:=Z.of_nat (tq_step_w s);
         qz_ext:=Z.of_nat (tq_width s);qz_shift:=tq_shift_of root (tqi_axis_w ids)|} end.
Definition tq_zwindow syntax ids s (j t:Z) : list tq_zaxis :=
  let tap:=t mod Z.of_nat (tq_taps s) in
  let kw:=Z.of_nat (tq_kernel_w s) in let kh:=Z.of_nat (tq_kernel_h s) in
  let ow:=Z.of_nat (tq_out_w s) in let oh:=Z.of_nat (tq_out_h s) in
  match tqi_dims ids with
  | 1%nat=>[tq_zaxis_of syntax ids s 2 j tap]
  | 2%nat=>[tq_zaxis_of syntax ids s 1 (j/ow) (tap/kw);tq_zaxis_of syntax ids s 2 (j mod ow) (tap mod kw)]
  | _=>[tq_zaxis_of syntax ids s 0 ((j/ow)/oh) ((tap/kw)/kh);tq_zaxis_of syntax ids s 1 ((j/ow) mod oh) ((tap/kw) mod kh);
        tq_zaxis_of syntax ids s 2 (j mod ow) (tap mod kw)] end.
Definition tq_zcolumn syntax ids s j t :=
  match tq_zwindow syntax ids s j t with
  | [zw]=>qz_column zw
  | [zh;zw]=>qz_column zh*Z.of_nat (tq_width s)+qz_column zw
  | [zd;zh;zw]=>(qz_column zd*Z.of_nat (tq_height s*tq_width s)+qz_column zh*Z.of_nat (tq_width s))+qz_column zw
  | _=>0 end.
Definition tq_zlocal syntax ids s j t := (t/Z.of_nat (tq_taps s))*Z.of_nat (tq_plane s)+tq_zcolumn syntax ids s j t.
(** The inside flag: the left-to-right conjunction of [inside_a] and [aligned_a] of every axis. *)
Definition tq_zflags syntax ids s j t := flat_map (fun z=>[qz_inside z;qz_aligned z]) (tq_zwindow syntax ids s j t).
Definition tq_zinside syntax ids s j t :=
  match tq_zflags syntax ids s j t with b0::rest=>fold_left andb rest b0 | []=>true end.

(** ** One axis against the machine *)
Lemma tq_axis_link : forall extent step dilation pad shift (o k:nat),
  (0<step)%nat -> (0<extent)%nat -> 0<=shift<Z.of_nat (step*extent) -> (Z.of_nat pad+shift) mod Z.of_nat (step*extent)=0 ->
  let z:={|qz_o:=Z.of_nat o;qz_k:=Z.of_nat k;qz_dl:=Z.of_nat dilation;qz_pad:=Z.of_nat pad;qz_step:=Z.of_nat step;
    qz_ext:=Z.of_nat extent;qz_shift:=shift|} in
  qz_inside z && qz_aligned z=tq_axis_inb pad step extent (o+k*dilation) /\ 0<=qz_column z<Z.of_nat extent /\
  (tq_axis_inb pad step extent (o+k*dilation)=true -> qz_column z=Z.of_nat (tq_axis_coord pad step (o+k*dilation))).
Proof.
  intros extent step dilation pad shift o k S E Shift Wrap z.
  rewrite Nat2Z.inj_mul in Shift,Wrap.
  assert (Sum:qz_sum z=Z.of_nat (o+k*dilation)) by (unfold qz_sum,z;cbn [qz_o qz_k qz_dl];lia).
  set (v:=(o+k*dilation)%nat) in *.
  assert (Dil:0<=qz_dilated z<Z.of_nat step*Z.of_nat extent) by (unfold qz_dilated;cbn [qz_step qz_ext z];apply Z.mod_pos_bound;nia).
  assert (Col:0<=qz_column z<Z.of_nat extent).
  { unfold qz_column;cbn [qz_step z];split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]. }
  (* within the range, the wrapped coordinate is [v - pad] *)
  assert (InRange:(pad<=v<=pad+step*(extent-1))%nat -> qz_dilated z=Z.of_nat (v-pad)).
  { intros [Lo Hi];unfold qz_dilated;cbn [qz_step qz_ext qz_shift z];rewrite Sum.
    replace (Z.of_nat v+shift) with (Z.of_nat (v-pad)+(Z.of_nat pad+shift)) by lia.
    rewrite Z.add_mod,Wrap,Z.add_0_r,Z.mod_mod by nia.
    apply Z.mod_small;nia. }
  split;[|split;[exact Col|]].
  - unfold qz_inside,qz_aligned;cbn [qz_pad qz_step qz_ext z];rewrite Sum.
    unfold tq_axis_inb.
    destruct (Nat.leb_spec pad v) as [Lo|Lo];destruct (Nat.leb_spec v (pad+step*(extent-1))) as [Hi|Hi].
    + rewrite (proj2 (Z.leb_le _ _)) by lia;rewrite (proj2 (Z.leb_le (Z.of_nat v) _)) by nia;cbn [andb].
      rewrite InRange by lia.
      rewrite <-Nat2Z.inj_mod.
      destruct (Nat.eqb_spec ((v-pad) mod step) 0) as [M|M];[rewrite M;reflexivity|].
      apply Z.eqb_neq;lia.
    + rewrite (proj2 (Z.leb_le _ _)) by lia;rewrite (proj2 (Z.leb_gt (Z.of_nat v) _)) by nia;reflexivity.
    + rewrite (proj2 (Z.leb_gt _ _)) by lia;reflexivity.
    + rewrite (proj2 (Z.leb_gt _ _)) by lia;reflexivity.
  - intros Inside;apply tq_axis_inb_spec in Inside as [Range _];[|exact S].
    unfold qz_column;rewrite InRange by exact Range;cbn [qz_step z].
    unfold tq_axis_coord;rewrite Nat2Z.inj_div;reflexivity.
Qed.

Lemma tq_unit_coord : forall d,tq_axis_coord 0 1 (0+0*d)=0%nat.
Proof. intros d;unfold tq_axis_coord;rewrite Nat.mul_0_l;reflexivity. Qed.
(** The shift constant of a checked axis. *)
Lemma tq_axis_shift_facts : forall root a extent step dilation pad,
  tq_axis_checkb root a extent step dilation pad=true ->
  0<=tq_shift_of root a<Z.of_nat (step*extent) /\ (Z.of_nat pad+tq_shift_of root a) mod Z.of_nat (step*extent)=0.
Proof.
  intros root a extent step dilation pad Checked;destruct (tq_axis_checkb_facts _ _ _ _ _ _ Checked) as [_ _ _ _ _ [shift [Sh [R M]]]].
  unfold tq_shift_of;rewrite Sh;split;assumption.
Qed.

Lemma tq_fold_andb_true : forall l,fold_left andb l true=forallb (fun b=>b) l.
Proof.
  assert (F:forall l b,fold_left andb l b=b && forallb (fun b=>b) l).
  { induction l as [|x l IH];intros b;cbn;[rewrite Bool.andb_true_r;reflexivity|rewrite IH,Bool.andb_assoc;reflexivity]. }
  intros l;rewrite F;reflexivity.
Qed.
Lemma tq_fold_andb : forall l b,fold_left andb l b=b && forallb (fun b=>b) l.
Proof. induction l as [|x l IH];intros b;cbn;[rewrite Bool.andb_true_r;reflexivity|rewrite IH,Bool.andb_assoc;reflexivity]. Qed.

(** For a position and a term in range, the window is the machine's: the flag is [tq_insideb], the
    offset stays in the batch and is the input index of a present term. *)
Theorem tq_zwindow_index : forall syntax ids s (p k:nat),tq_source_facts syntax ids s ->
  (p<tq_out_plane s)%nat -> (k<tq_terms s)%nat ->
  tq_zinside syntax ids s (Z.of_nat p) (Z.of_nat k)=tq_insideb s p k /\
  0<=tq_zlocal syntax ids s (Z.of_nat p) (Z.of_nat k)<Z.of_nat (tq_in_channels s*tq_plane s) /\
  (tq_insideb s p k=true -> tq_zlocal syntax ids s (Z.of_nat p) (Z.of_nat k)=Z.of_nat (tq_input_index s 0 p k)).
Proof.
  intros syntax ids s p k Facts P K.
  pose proof (tq_shape_validb_facts _ (tqf_shape _ _ _ Facts)) as Shape.
  pose proof (tq_taps_positive s Shape) as T0.
  destruct (tqs_d _ Shape) as [Ed0 Kd0 Sd0 Dd0 Od0];destruct (tqs_h _ Shape) as [Eh0 Kh0 Sh0 Dh0 Oh0];
    destruct (tqs_w _ Shape) as [Ew0 Kw0 Sw0 Dw0 Ow0].
  destruct (tq_term_ranges s Shape k K) as [Ic [Kd [Kh Kw]]];destruct (tq_pos_ranges s Shape p P) as [Pd [Ph Pw]].
  assert (RowRange:(k/tq_taps s+1<=tq_in_channels s)%nat).
  { assert ((k/tq_taps s<tq_in_channels s)%nat) by (apply Nat.Div0.div_lt_upper_bound;unfold tq_terms in K;nia);lia. }
  unfold tq_zlocal,tq_zcolumn,tq_zinside,tq_zflags,tq_insideb,tq_input_index,tq_input_at.
  unfold tq_spread_d,tq_spread_h,tq_spread_w,tq_term_channel.
  destruct (tqf_dims _ _ _ Facts) as [One|[Two|Three]].
  - destruct (tq_window_flat1 _ _ _ One (tqf_window _ _ _ Facts)) as (_&D1&KD1&SD1&DD1&PD0&OD1&H1&KH1&SH1&DH1&PH0&OH1&CAw&_).
    destruct (tq_axis_shift_facts _ _ _ _ _ _ CAw) as [ShW WrW].
    unfold tq_zwindow;rewrite One;cbn [tq_zaxis_of flat_map app].
    repeat first [rewrite <-Nat2Z.inj_div|rewrite <-Nat2Z.inj_mod].
    assert (Taps:tq_taps s=tq_kernel_w s) by (unfold tq_taps;rewrite KD1,KH1;lia).
    assert (Pl:tq_plane s=tq_width s) by (unfold tq_plane;rewrite D1,H1;lia).
    assert (Pq:(p<tq_out_w s)%nat) by (unfold tq_out_plane in P;rewrite OD1,OH1 in P;lia).
    assert (Hpw:tq_pos_w s p=p) by (unfold tq_pos_w;apply Nat.mod_small,Pq).
    assert (Hph:tq_pos_h s p=0%nat) by (unfold tq_pos_h;rewrite OH1;apply Nat.mod_1_r).
    assert (Hpd:tq_pos_d s p=0%nat) by (unfold tq_pos_d;rewrite OH1,Nat.div_1_r,(Nat.div_small p) by exact Pq;reflexivity).
    assert (Kq:(k mod tq_taps s<tq_kernel_w s)%nat) by (rewrite <-Taps;apply Nat.mod_upper_bound;lia).
    assert (Hkw:tq_term_kw s k=(k mod tq_taps s)%nat) by (unfold tq_term_kw;apply Nat.mod_small,Kq).
    assert (Hkh:tq_term_kh s k=0%nat) by (unfold tq_term_kh;rewrite KH1;apply Nat.mod_1_r).
    assert (Hkd:tq_term_kd s k=0%nat) by (unfold tq_term_kd;rewrite KH1,Nat.div_1_r,(Nat.div_small (k mod tq_taps s)) by exact Kq;reflexivity).
    rewrite Hpw,Hph,Hpd,Hkw,Hkh,Hkd,PD0,PH0,SD1,SH1,D1,H1.
    destruct (tq_axis_link (tq_width s) (tq_step_w s) (tq_dilation_w s) (tq_pad_w s) _ p (k mod tq_taps s) Sw0 Ew0 ShW WrW) as [In [Range Index]].
    cbn [fold_left];rewrite In.
    assert (U:tq_axis_inb 0 1 1 (0+0*tq_dilation_d s)=true) by reflexivity.
    assert (U':tq_axis_inb 0 1 1 (0+0*tq_dilation_h s)=true) by reflexivity.
    rewrite U,U';cbn [andb].
    split;[reflexivity|split].
    + rewrite Pl;nia.
    + intros Inside;rewrite (Index Inside),Pl.
      rewrite (tq_unit_coord (tq_dilation_d s)),(tq_unit_coord (tq_dilation_h s));lia.
  - destruct (tq_window_flat2 _ _ _ Two (tqf_window _ _ _ Facts)) as (_&_&_&_&D1&KD1&SD1&DD1&PD0&OD1&CAh&CAw).
    destruct (tq_axis_shift_facts _ _ _ _ _ _ CAh) as [ShH WrH];destruct (tq_axis_shift_facts _ _ _ _ _ _ CAw) as [ShW WrW].
    unfold tq_zwindow;rewrite Two;cbn [tq_zaxis_of flat_map app].
    assert (Taps:tq_taps s=(tq_kernel_h s*tq_kernel_w s)%nat) by (unfold tq_taps;rewrite KD1;lia).
    assert (Pl:tq_plane s=(tq_height s*tq_width s)%nat) by (unfold tq_plane;rewrite D1;lia).
    assert (Pq:(p/tq_out_w s<tq_out_h s)%nat).
    { apply Nat.Div0.div_lt_upper_bound;unfold tq_out_plane in P;rewrite OD1 in P;nia. }
    assert (Kq:((k mod tq_taps s)/tq_kernel_w s<tq_kernel_h s)%nat).
    { apply Nat.Div0.div_lt_upper_bound;pose proof (Nat.mod_upper_bound k (tq_taps s) ltac:(lia));rewrite Taps in *;nia. }
    assert (Hph:tq_pos_h s p=(p/tq_out_w s)%nat) by (unfold tq_pos_h;apply Nat.mod_small,Pq).
    assert (Hpd:tq_pos_d s p=0%nat) by (unfold tq_pos_d;apply Nat.div_small,Pq).
    assert (Hkh:tq_term_kh s k=((k mod tq_taps s)/tq_kernel_w s)%nat) by (unfold tq_term_kh;apply Nat.mod_small,Kq).
    assert (Hkd:tq_term_kd s k=0%nat) by (unfold tq_term_kd;apply Nat.div_small,Kq).
    rewrite Hph,Hpd,Hkh,Hkd,PD0,SD1,D1.
    unfold tq_pos_w,tq_term_kw.
    repeat first [rewrite <-Nat2Z.inj_div|rewrite <-Nat2Z.inj_mod].
    destruct (tq_axis_link (tq_height s) (tq_step_h s) (tq_dilation_h s) (tq_pad_h s) _ (p/tq_out_w s) ((k mod tq_taps s)/tq_kernel_w s) Sh0 Eh0 ShH WrH) as [InH [RangeH IndexH]].
    destruct (tq_axis_link (tq_width s) (tq_step_w s) (tq_dilation_w s) (tq_pad_w s) _ (p mod tq_out_w s) ((k mod tq_taps s) mod tq_kernel_w s) Sw0 Ew0 ShW WrW)
      as [InW [RangeW IndexW]].
    cbn [fold_left].
    replace (((qz_inside _ && qz_aligned _) && qz_inside _) && qz_aligned _) with
      ((qz_inside (tq_zaxis_of syntax ids s 1 (Z.of_nat (p/tq_out_w s)) (Z.of_nat ((k mod tq_taps s)/tq_kernel_w s))) &&
        qz_aligned (tq_zaxis_of syntax ids s 1 (Z.of_nat (p/tq_out_w s)) (Z.of_nat ((k mod tq_taps s)/tq_kernel_w s)))) &&
       (qz_inside (tq_zaxis_of syntax ids s 2 (Z.of_nat (p mod tq_out_w s)) (Z.of_nat ((k mod tq_taps s) mod tq_kernel_w s))) &&
        qz_aligned (tq_zaxis_of syntax ids s 2 (Z.of_nat (p mod tq_out_w s)) (Z.of_nat ((k mod tq_taps s) mod tq_kernel_w s)))))
      by (rewrite !Bool.andb_assoc;reflexivity).
    cbn [tq_zaxis_of] in InH,InW,RangeH,RangeW,IndexH,IndexW|-*.
    rewrite InH,InW.
    assert (U:tq_axis_inb 0 1 1 (0+0*tq_dilation_d s)=true) by reflexivity.
    rewrite U;cbn [andb].
    split;[reflexivity|split].
    + rewrite Pl;nia.
    + intros Inside;apply Bool.andb_true_iff in Inside as [Ih Iw].
      rewrite (IndexH Ih),(IndexW Iw),Pl,(tq_unit_coord (tq_dilation_d s));lia.
  - destruct (tq_window_flat3 _ _ _ Three (tqf_window _ _ _ Facts)) as (_&_&_&_&_&_&_&CAd&CAh&CAw).
    destruct (tq_axis_shift_facts _ _ _ _ _ _ CAd) as [ShD WrD];destruct (tq_axis_shift_facts _ _ _ _ _ _ CAh) as [ShH WrH].
    destruct (tq_axis_shift_facts _ _ _ _ _ _ CAw) as [ShW WrW].
    unfold tq_zwindow;rewrite Three;cbn [tq_zaxis_of flat_map app].
    unfold tq_pos_d,tq_pos_h,tq_pos_w,tq_term_kd,tq_term_kh,tq_term_kw in *.
    repeat first [rewrite <-Nat2Z.inj_div|rewrite <-Nat2Z.inj_mod].
    destruct (tq_axis_link (tq_depth s) (tq_step_d s) (tq_dilation_d s) (tq_pad_d s) _ ((p/tq_out_w s)/tq_out_h s) (((k mod tq_taps s)/tq_kernel_w s)/tq_kernel_h s) Sd0 Ed0 ShD WrD) as [InD [RangeD IndexD]].
    destruct (tq_axis_link (tq_height s) (tq_step_h s) (tq_dilation_h s) (tq_pad_h s) _ ((p/tq_out_w s) mod tq_out_h s) (((k mod tq_taps s)/tq_kernel_w s) mod tq_kernel_h s) Sh0 Eh0 ShH WrH) as [InH [RangeH IndexH]].
    destruct (tq_axis_link (tq_width s) (tq_step_w s) (tq_dilation_w s) (tq_pad_w s) _ (p mod tq_out_w s) ((k mod tq_taps s) mod tq_kernel_w s) Sw0 Ew0 ShW WrW) as [InW [RangeW IndexW]].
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

(** ** Axes ready from the root constants *)
Lemma tq_ready_of : forall root env a zero o k (vo vk:Z) extent kernel step dilation pad out,
  (forall id v,tc_constant_is root id Index v=true -> 0<=v<9223372036854775808 -> env id=Some (ScalarBinding (Bits Index v))) ->
  tq_axis_checkb root a extent step dilation pad=true -> tq_axis_facts extent kernel step dilation out ->
  env zero=Some (ScalarBinding (Bits Index 0)) ->
  env o=Some (ScalarBinding (Bits Index vo)) -> env k=Some (ScalarBinding (Bits Index vk)) ->
  0<=vo<Z.of_nat out -> 0<=vk<Z.of_nat kernel ->
  Z.of_nat out+Z.of_nat kernel*Z.of_nat dilation+2*Z.of_nat (step*extent)+Z.of_nat pad<9223372036854775808 ->
  tq_axis_ready env a zero o k {|qz_o:=vo;qz_k:=vk;qz_dl:=Z.of_nat dilation;qz_pad:=Z.of_nat pad;qz_step:=Z.of_nat step;
    qz_ext:=Z.of_nat extent;qz_shift:=tq_shift_of root a|}.
Proof.
  intros root env a zero o k vo vk extent kernel step dilation pad out Constant Checked Axis Hz Ho Hk Vo Vk Small.
  destruct (tq_axis_checkb_facts _ _ _ _ _ _ Checked) as [D P L E S [shift [Sh [R M]]]].
  destruct Axis as [Ex Kn St Dl Ot].
  assert (ShiftIs:tq_shift_of root a=shift) by (unfold tq_shift_of;rewrite Sh;reflexivity).
  rewrite Nat2Z.inj_mul in R.
  assert (KD:vk*Z.of_nat dilation<=Z.of_nat kernel*Z.of_nat dilation) by (apply Z.mul_le_mono_nonneg_r;lia).
  constructor;cbn [qz_o qz_k qz_dl qz_pad qz_step qz_ext qz_shift].
  - exact Ho.
  - exact Hk.
  - exact Hz.
  - destruct (tqa_dilated a);[apply Constant;[exact D|nia]|rewrite D;reflexivity].
  - apply Constant;[exact P|lia].
  - replace (Z.of_nat pad+Z.of_nat step*(Z.of_nat extent-1)) with (Z.of_nat (pad+step*(extent-1))) by nia.
    apply Constant;[exact L|nia].
  - rewrite <-Nat2Z.inj_mul;apply Constant;[exact E|nia].
  - rewrite ShiftIs.
    apply Constant;[unfold tc_constant_is;unfold tg_root_index in Sh;rewrite Sh;apply Z.eqb_refl|lia].
  - apply Constant;[exact S|nia].
  - unfold qz_sum;cbn [qz_o qz_k qz_dl qz_pad qz_step qz_ext qz_shift];rewrite ShiftIs;nia.
Qed.

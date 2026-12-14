(** The integer window of the TF32 convolution source: for a position [j] and term [t], the
    coordinates the window decomposition computes, its inside flag and in-batch offset, and
    their agreement with the machine model ([tg_zwindow_index]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupEpilogue.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldFoldRun.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration Tf32SourceEvent.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvFacts Tf32ConvIteration Tf32ConvShape.
Import ListNotations.
Open Scope Z_scope.

(** ** The integer window of position [j] and term [t] *)
Definition tg_zaxis_of s (axis:nat) o k : tg_zaxis :=
  match axis with
  | O=>{|tz_o:=o;tz_k:=k;tz_st:=Z.of_nat (tg_stride_d s);tz_dl:=Z.of_nat (tg_dilation_d s);tz_pad:=Z.of_nat (tg_pad_d s);
         tz_ext:=Z.of_nat (tg_depth s)|}
  | S O=>{|tz_o:=o;tz_k:=k;tz_st:=Z.of_nat (tg_stride_h s);tz_dl:=Z.of_nat (tg_dilation_h s);tz_pad:=Z.of_nat (tg_pad_h s);
         tz_ext:=Z.of_nat (tg_height s)|}
  | _=>{|tz_o:=o;tz_k:=k;tz_st:=Z.of_nat (tg_stride_w s);tz_dl:=Z.of_nat (tg_dilation_w s);tz_pad:=Z.of_nat (tg_pad_w s);
         tz_ext:=Z.of_nat (tg_width s)|} end.
Definition tg_zwindow (dims:nat) s (j t:Z) : list tg_zaxis :=
  let tap:=t mod Z.of_nat (tg_taps s) in
  let kw:=Z.of_nat (tg_kernel_w s) in let kh:=Z.of_nat (tg_kernel_h s) in
  let ow:=Z.of_nat (tg_out_w s) in let oh:=Z.of_nat (tg_out_h s) in
  match dims with
  | 1%nat=>[tg_zaxis_of s 2 j tap]
  | 2%nat=>[tg_zaxis_of s 1 (j/ow) (tap/kw);tg_zaxis_of s 2 (j mod ow) (tap mod kw)]
  | _=>[tg_zaxis_of s 0 ((j/ow)/oh) ((tap/kw)/kh);tg_zaxis_of s 1 ((j/ow) mod oh) ((tap/kw) mod kh);
        tg_zaxis_of s 2 (j mod ow) (tap mod kw)] end.
Definition tg_zcolumn ids s j t :=
  match tgi_dims ids,tg_zwindow (tgi_dims ids) s j t with
  | 1%nat,[zw]=>tz_coord (tgi_axis_w ids) zw
  | 2%nat,[zh;zw]=>tz_coord (tgi_axis_h ids) zh*Z.of_nat (tg_width s)+tz_coord (tgi_axis_w ids) zw
  | _,[zd;zh;zw]=>(tz_coord (tgi_axis_d ids) zd*Z.of_nat (tg_height s*tg_width s)+tz_coord (tgi_axis_h ids) zh*Z.of_nat (tg_width s))+
    tz_coord (tgi_axis_w ids) zw
  | _,_=>0 end.
Definition tg_zlocal ids s j t := (t/Z.of_nat (tg_taps s))*Z.of_nat (tg_plane s)+tg_zcolumn ids s j t.
Definition tg_zinside ids s j t :=
  match tgi_dims ids,tg_zwindow (tgi_dims ids) s j t with
  | 1%nat,[zw]=>tz_inside (tgi_axis_w ids) zw
  | 2%nat,[zh;zw]=>tz_inside (tgi_axis_h ids) zh && tz_inside (tgi_axis_w ids) zw
  | _,[zd;zh;zw]=>tz_inside (tgi_axis_d ids) zd && tz_inside (tgi_axis_h ids) zh && tz_inside (tgi_axis_w ids) zw
  | _,_=>true end.

(** ** One axis against the machine *)
Lemma tg_axis_link : forall a extent kernel stride dilation pad (o k:nat),
  tg_axis_facts extent kernel stride dilation pad -> (tax_padded a=false -> pad=0%nat) ->
  (o<tg_axis_out extent kernel stride dilation pad)%nat -> (k<kernel)%nat ->
  let z:={|tz_o:=Z.of_nat o;tz_k:=Z.of_nat k;tz_st:=Z.of_nat stride;tz_dl:=Z.of_nat dilation;tz_pad:=Z.of_nat pad;
    tz_ext:=Z.of_nat extent|} in
  tz_inside a z=tg_axis_inb pad extent (o*stride+k*dilation) /\ 0<=tz_coord a z<Z.of_nat extent /\
  (tg_axis_inb pad extent (o*stride+k*dilation)=true -> tz_coord a z=Z.of_nat (o*stride+k*dilation-pad)) /\
  tz_sum z=Z.of_nat (o*stride+k*dilation).
Proof.
  intros a extent kernel stride dilation pad o k Axis Unpadded O K z.
  pose proof (tg_axis_spread_bound _ _ _ _ _ Axis o k O K) as Spread.
  pose proof (tgx_pad _ _ _ _ _ Axis) as Pad.
  assert (Sum:tz_sum z=Z.of_nat (o*stride+k*dilation)) by (unfold tz_sum,z;cbn [tz_o tz_k tz_st tz_dl];lia).
  unfold tz_inside,tz_coord,tg_zcoord;rewrite Sum;cbn [tz_pad tz_ext z].
  set (v:=(o*stride+k*dilation)%nat) in *.
  destruct (tax_padded a) eqn:Padded.
  - split;[|split;[apply Z.mod_pos_bound;lia|split;[|reflexivity]]].
    + unfold tg_zin,tg_axis_inb.
      destruct (Nat.leb_spec pad v);destruct (Nat.ltb_spec v (pad+extent));
        destruct (Z.leb_spec (Z.of_nat pad) (Z.of_nat v));destruct (Z.leb_spec (Z.of_nat v) (Z.of_nat extent+Z.of_nat pad-1));
        cbn;(reflexivity||lia).
    + intros Inside;apply tg_axis_inb_spec in Inside.
      rewrite (Z.mod_unique (Z.of_nat v+(Z.of_nat extent-Z.of_nat pad)) (Z.of_nat extent) 1 (Z.of_nat (v-pad))) by lia;reflexivity.
  - specialize (Unpadded eq_refl);subst pad.
    split;[symmetry;apply (tg_axis_unpadded_inside _ _ _ _ _ Axis);[reflexivity|exact O|exact K]|].
    split;[lia|split;[intros _;lia|reflexivity]].
Qed.
Lemma tg_axis_unpadded : forall syntax a extent stride dilation pad,
  tg_axis_checkb (wf_root syntax) a extent stride dilation pad=true -> tax_padded a=false -> pad=0%nat.
Proof. intros syntax a extent stride dilation pad Checked Np;destruct (tg_axis_checkb_facts _ _ _ _ _ _ Checked) as [_ _ P];rewrite Np in P;exact P. Qed.
(** The padded coordinate of an axis is small: below [3 * extent]. *)
Lemma tg_axis_zbound : forall extent kernel stride dilation pad (o k:Z),
  tg_axis_facts extent kernel stride dilation pad -> 0<=o<Z.of_nat (tg_axis_out extent kernel stride dilation pad) ->
  0<=k<Z.of_nat kernel -> o*Z.of_nat stride+k*Z.of_nat dilation<Z.of_nat extent+2*Z.of_nat pad.
Proof.
  intros extent kernel stride dilation pad o k Axis O K.
  pose proof (tg_axis_spread_bound _ _ _ _ _ Axis (Z.to_nat o) (Z.to_nat k) ltac:(lia) ltac:(lia)) as B.
  apply Nat2Z.inj_lt in B;rewrite Nat2Z.inj_add,!Nat2Z.inj_mul,!Z2Nat.id in B by lia;lia.
Qed.

(** The row-major offset of in-range coordinates stays inside the batch. *)
Lemma tg_div_bounds : forall a b,0<=a -> 0<b -> 0<=a/b<=a.
Proof. intros a b A B;split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;nia]. Qed.
Lemma tg_div_below : forall a b c,0<=a<b*c -> 0<b -> a/b<c.
Proof. intros a b c A B;apply Z.div_lt_upper_bound;lia. Qed.
Lemma tg_le_mul : forall (a b:nat),(0<b)%nat -> (a<=b*a)%nat.
Proof. intros a b B;nia. Qed.
Lemma tg_offset2_bound : forall ch cw (H W:Z),0<=ch<H -> 0<=cw<W -> 0<=ch*W+cw<H*W.
Proof.
  intros ch cw H W Ch Cw;split;[nia|].
  assert ((ch+1)*W<=H*W) by (apply Z.mul_le_mono_nonneg_r;lia);nia.
Qed.
Lemma tg_offset3_bound : forall ic cd ch cw (IC D H W:Z),0<=ic -> ic+1<=IC -> 0<=cd<D -> 0<=ch<H -> 0<=cw<W ->
  0<=ic*(D*H*W)+((cd*(H*W)+ch*W)+cw)<IC*(D*H*W).
Proof.
  intros ic cd ch cw IC D H W I0 I1 Cd Ch Cw.
  assert (A:0<=ch*W+cw<H*W) by (split;[nia|assert ((ch+1)*W<=H*W) by (apply Z.mul_le_mono_nonneg_r;lia);nia]).
  assert (B:0<=cd*(H*W)+(ch*W+cw)<D*(H*W)) by (split;[nia|assert ((cd+1)*(H*W)<=D*(H*W)) by (apply Z.mul_le_mono_nonneg_r;lia);nia]).
  assert (C:(ic+1)*(D*H*W)<=IC*(D*H*W)) by (apply Z.mul_le_mono_nonneg_r;nia).
  split;nia.
Qed.

(** For a position and a term in range, the window is the machine's: the flag is [tg_insideb], the
    offset stays in the batch and is the input index of an inside term. *)
Theorem tg_zwindow_index : forall syntax ids s (p k:nat),tg_source_facts syntax ids s ->
  (p<tg_out_plane s)%nat -> (k<tg_terms s)%nat ->
  tg_zinside ids s (Z.of_nat p) (Z.of_nat k)=tg_insideb s p k /\
  0<=tg_zlocal ids s (Z.of_nat p) (Z.of_nat k)<Z.of_nat (tg_in_channels s*tg_plane s) /\
  (tg_insideb s p k=true -> tg_zlocal ids s (Z.of_nat p) (Z.of_nat k)=Z.of_nat (tg_input_index s 0 p k)).
Proof.
  intros syntax ids s p k Facts P K.
  pose proof (tg_shape_validb_facts _ (tgf_shape _ _ _ Facts)) as Shape.
  pose proof (tg_taps_positive s Shape) as T0;destruct (tg_out_positive s Shape) as [D0 [H0 W0]].
  destruct (tg_kernels_positive s Shape) as [Kd0 [Kh0 Kw0]];destruct (tg_extents_positive s Shape) as [Ed [Eh Ew]].
  destruct (tg_term_ranges s Shape k K) as [Ic [Kd [Kh Kw]]];destruct (tg_pos_ranges s Shape p P) as [Pd [Ph Pw]].
  pose proof (tgs_d _ Shape) as Ad;pose proof (tgs_h _ Shape) as Ah;pose proof (tgs_w _ Shape) as Aw.
  assert (RowRange:(k/tg_taps s+1<=tg_in_channels s)%nat).
  { assert ((k/tg_taps s<tg_in_channels s)%nat) by (apply Nat.Div0.div_lt_upper_bound;unfold tg_terms in K;nia);lia. }
  unfold tg_zlocal,tg_zcolumn,tg_zinside,tg_insideb,tg_input_index,tg_input_at.
  unfold tg_spread_d,tg_spread_h,tg_spread_w,tg_term_channel.
  destruct (tgf_dims _ _ _ Facts) as [One|[Two|Three]].
  - destruct (tg_window_flat1 _ _ _ One (tgf_window _ _ _ Facts)) as [D1 [H1 [KD1 [KH1 [Sd [Dd [Pd0 [Sh [Dh [Ph0 [Cw _]]]]]]]]]]].
    unfold tg_zwindow;rewrite One;cbn [tg_zaxis_of].
    repeat first [rewrite <-Nat2Z.inj_div|rewrite <-Nat2Z.inj_mod].
    assert (Od:tg_out_d s=1%nat) by (unfold tg_out_d,tg_axis_out;rewrite D1,KD1,Sd,Dd,Pd0;reflexivity).
    assert (Oh:tg_out_h s=1%nat) by (unfold tg_out_h,tg_axis_out;rewrite H1,KH1,Sh,Dh,Ph0;reflexivity).
    assert (Taps:tg_taps s=tg_kernel_w s) by (unfold tg_taps;rewrite KD1,KH1;lia).
    assert (Pl:tg_plane s=tg_width s) by (unfold tg_plane;rewrite D1,H1;lia).
    assert (Pq:(p<tg_out_w s)%nat) by (unfold tg_out_plane in P;rewrite Od,Oh in P;lia).
    assert (Kq:(k mod tg_taps s<tg_kernel_w s)%nat) by (rewrite <-Taps;apply Nat.mod_upper_bound;lia).
    assert (Hpw:tg_pos_w s p=p) by (unfold tg_pos_w;apply Nat.mod_small,Pq).
    assert (Hph:tg_pos_h s p=0%nat) by (unfold tg_pos_h;rewrite Oh;apply Nat.mod_1_r).
    assert (Hpd:tg_pos_d s p=0%nat) by (unfold tg_pos_d;rewrite Oh,Nat.div_1_r,(Nat.div_small p) by exact Pq;reflexivity).
    assert (Hkw:tg_term_kw s k=(k mod tg_taps s)%nat) by (unfold tg_term_kw;apply Nat.mod_small,Kq).
    assert (Hkh:tg_term_kh s k=0%nat) by (unfold tg_term_kh;rewrite KH1;apply Nat.mod_1_r).
    assert (Hkd:tg_term_kd s k=0%nat) by (unfold tg_term_kd;rewrite KH1,Nat.div_1_r,(Nat.div_small (k mod tg_taps s)) by exact Kq;reflexivity).
    rewrite Hpw,Hph,Hpd,Hkw,Hkh,Hkd,Sd,Dd,Pd0,Sh,Dh,Ph0,D1,H1.
    destruct (tg_axis_link (tgi_axis_w ids) _ _ _ _ _ p (k mod tg_taps s) Aw (tg_axis_unpadded _ _ _ _ _ _ Cw) Pq Kq)
      as [In [Range [Index _]]].
    rewrite In;cbn [tg_axis_inb Nat.leb Nat.ltb Nat.add Nat.mul andb].
    split;[reflexivity|split].
    + rewrite Pl;nia.
    + intros Inside;rewrite (Index Inside),Pl;lia.
  - destruct (tg_window_flat2 _ _ _ Two (tgf_window _ _ _ Facts)) as [_ [_ [_ [D1 [KD1 [Sd [Dd [Pd0 [CAh CAw]]]]]]]]].
    unfold tg_zwindow;rewrite Two;cbn [tg_zaxis_of].
    assert (Od:tg_out_d s=1%nat) by (unfold tg_out_d,tg_axis_out;rewrite D1,KD1,Sd,Dd,Pd0;reflexivity).
    assert (Taps:tg_taps s=(tg_kernel_h s*tg_kernel_w s)%nat) by (unfold tg_taps;rewrite KD1;lia).
    assert (Pl:tg_plane s=(tg_height s*tg_width s)%nat) by (unfold tg_plane;rewrite D1;lia).
    assert (Pq:(p/tg_out_w s<tg_out_h s)%nat).
    { apply Nat.Div0.div_lt_upper_bound;unfold tg_out_plane in P;rewrite Od in P;nia. }
    assert (Kq:((k mod tg_taps s)/tg_kernel_w s<tg_kernel_h s)%nat).
    { apply Nat.Div0.div_lt_upper_bound;pose proof (Nat.mod_upper_bound k (tg_taps s) ltac:(lia));rewrite Taps in *;nia. }
    assert (Kwq:((k mod tg_taps s) mod tg_kernel_w s<tg_kernel_w s)%nat) by (apply Nat.mod_upper_bound;lia).
    assert (Pwq:(p mod tg_out_w s<tg_out_w s)%nat) by (apply Nat.mod_upper_bound;lia).
    assert (Hph:tg_pos_h s p=(p/tg_out_w s)%nat) by (unfold tg_pos_h;apply Nat.mod_small,Pq).
    assert (Hpd:tg_pos_d s p=0%nat) by (unfold tg_pos_d;apply Nat.div_small,Pq).
    assert (Hkh:tg_term_kh s k=((k mod tg_taps s)/tg_kernel_w s)%nat) by (unfold tg_term_kh;apply Nat.mod_small,Kq).
    assert (Hkd:tg_term_kd s k=0%nat) by (unfold tg_term_kd;apply Nat.div_small,Kq).
    rewrite Hph,Hpd,Hkh,Hkd,Sd,Dd,Pd0,D1.
    unfold tg_pos_w,tg_term_kw.
    repeat first [rewrite <-Nat2Z.inj_div|rewrite <-Nat2Z.inj_mod].
    destruct (tg_axis_link (tgi_axis_h ids) _ _ _ _ _ (p/tg_out_w s) ((k mod tg_taps s)/tg_kernel_w s) Ah
      (tg_axis_unpadded _ _ _ _ _ _ CAh) Pq Kq) as [InH [RangeH [IndexH _]]].
    destruct (tg_axis_link (tgi_axis_w ids) _ _ _ _ _ (p mod tg_out_w s) ((k mod tg_taps s) mod tg_kernel_w s) Aw
      (tg_axis_unpadded _ _ _ _ _ _ CAw) Pwq Kwq) as [InW [RangeW [IndexW _]]].
    rewrite InH,InW;cbn [tg_axis_inb Nat.leb Nat.ltb Nat.add Nat.mul andb].
    split;[reflexivity|split].
    + rewrite Pl;nia.
    + intros Inside;apply Bool.andb_true_iff in Inside as [Ih Iw].
      rewrite (IndexH Ih),(IndexW Iw),Pl;lia.
  - destruct (tg_window_flat3 _ _ _ Three (tgf_window _ _ _ Facts)) as [_ [_ [_ [_ [_ [_ [CAd [CAh CAw]]]]]]]].
    unfold tg_zwindow;rewrite Three;cbn [tg_zaxis_of].
    assert (Pq:(p/tg_out_w s/tg_out_h s<tg_out_d s)%nat) by exact Pd.
    assert (Phq:((p/tg_out_w s) mod tg_out_h s<tg_out_h s)%nat) by exact Ph.
    assert (Pwq:(p mod tg_out_w s<tg_out_w s)%nat) by exact Pw.
    unfold tg_pos_d,tg_pos_h,tg_pos_w,tg_term_kd,tg_term_kh,tg_term_kw in *.
    repeat first [rewrite <-Nat2Z.inj_div|rewrite <-Nat2Z.inj_mod].
    destruct (tg_axis_link (tgi_axis_d ids) _ _ _ _ _ _ _ Ad (tg_axis_unpadded _ _ _ _ _ _ CAd) Pd Kd) as [InD [RangeD [IndexD _]]].
    destruct (tg_axis_link (tgi_axis_h ids) _ _ _ _ _ _ _ Ah (tg_axis_unpadded _ _ _ _ _ _ CAh) Ph Kh) as [InH [RangeH [IndexH _]]].
    destruct (tg_axis_link (tgi_axis_w ids) _ _ _ _ _ _ _ Aw (tg_axis_unpadded _ _ _ _ _ _ CAw) Pw Kw) as [InW [RangeW [IndexW _]]].
    rewrite InD,InH,InW.
    split;[reflexivity|split].
    + unfold tg_plane;rewrite !Nat2Z.inj_mul.
      apply tg_offset3_bound;lia.
    + intros Inside;apply Bool.andb_true_iff in Inside as [Inside Iw];apply Bool.andb_true_iff in Inside as [Id Ih].
      rewrite (IndexD Id),(IndexH Ih),(IndexW Iw);unfold tg_plane;lia.
Qed.

(** ** Axes ready from the root constants *)
Lemma tg_ready_of : forall root env a o k (vo vk:Z) extent kernel stride dilation pad,
  (forall id v,tc_constant_is root id Index v=true -> 0<=v<9223372036854775808 -> env id=Some (ScalarBinding (Bits Index v))) ->
  tg_axis_checkb root a extent stride dilation pad=true -> tg_axis_facts extent kernel stride dilation pad ->
  env o=Some (ScalarBinding (Bits Index vo)) -> env k=Some (ScalarBinding (Bits Index vk)) ->
  0<=vo<Z.of_nat (tg_axis_out extent kernel stride dilation pad) -> 0<=vk<Z.of_nat kernel ->
  4*Z.of_nat extent<9223372036854775808 ->
  tg_axis_ready env a o k (Build_tg_zaxis vo vk (Z.of_nat stride) (Z.of_nat dilation) (Z.of_nat pad) (Z.of_nat extent)).
Proof.
  intros root env a o k vo vk extent kernel stride dilation pad Constant Checked Axis Ho Hk Vo Vk Small.
  destruct (tg_axis_checkb_facts _ _ _ _ _ _ Checked) as [S D P].
  pose proof (tgx_stride _ _ _ _ _ Axis);pose proof (tgx_dilation _ _ _ _ _ Axis);pose proof (tgx_pad _ _ _ _ _ Axis).
  pose proof (tgx_stride_le _ _ _ _ _ Axis);pose proof (tgx_dilation_le _ _ _ _ _ Axis).
  pose proof (tg_axis_zbound _ _ _ _ _ vo vk Axis Vo Vk) as B.
  constructor;cbn [tz_o tz_k tz_st tz_dl tz_pad tz_ext].
  - exact Ho.
  - exact Hk.
  - destruct (tax_strided a);[apply Constant;[exact S|lia]|rewrite S;reflexivity].
  - destruct (tax_dilated a);[apply Constant;[exact D|lia]|rewrite D;reflexivity].
  - destruct (tax_padded a);[|exact I].
    destruct P as [P1 [P2 [P3 P4]]].
    rewrite Nat2Z.inj_sub,Nat2Z.inj_add in P2 by lia;rewrite Nat2Z.inj_sub in P4 by lia.
    repeat split;apply Constant;(assumption||lia).
  - unfold tz_sum;cbn [tz_o tz_k tz_st tz_dl tz_pad tz_ext].
    assert (0<=vo*Z.of_nat stride) by nia;assert (0<=vk*Z.of_nat dilation) by nia;lia.
Qed.
Lemma tg_coord_zrange : forall root a extent kernel stride dilation pad (vo vk:Z),
  tg_axis_checkb root a extent stride dilation pad=true -> tg_axis_facts extent kernel stride dilation pad ->
  0<=vo<Z.of_nat (tg_axis_out extent kernel stride dilation pad) -> 0<=vk<Z.of_nat kernel ->
  0<=tz_coord a (Build_tg_zaxis vo vk (Z.of_nat stride) (Z.of_nat dilation) (Z.of_nat pad) (Z.of_nat extent))<Z.of_nat extent.
Proof.
  intros root a extent kernel stride dilation pad vo vk Checked Axis Vo Vk.
  pose proof (tgx_pad _ _ _ _ _ Axis) as P.
  pose proof (tg_axis_zbound _ _ _ _ _ vo vk Axis Vo Vk) as B.
  unfold tz_coord,tg_zcoord,tz_sum;cbn [tz_o tz_k tz_st tz_dl tz_pad tz_ext].
  destruct (tax_padded a) eqn:Padded;[apply Z.mod_pos_bound;lia|].
  destruct (tg_axis_checkb_facts _ _ _ _ _ _ Checked) as [_ _ Pd];rewrite Padded in Pd;subst pad.
  split;[nia|lia].
Qed.


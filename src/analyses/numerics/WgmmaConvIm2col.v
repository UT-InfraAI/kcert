(** * The im2col form of the direct TF32 [wgmma] convolution: its A operand placed by TMA im2col loads
    (study/compiler_requests/h100-wgmma-conv, "The im2col form")

    In the im2col form ([wc_im2colb], analyses/wgmma/WgmmaConvPlan.v) the block tiles of the machine
    (spec/machine/WgmmaConvContraction.v) are linear ([wc_i2_geometry]: slot [n] of tile [t] is the output position
    [128*t + n] of the flattened (batch, row, column) order), and the producer stages the A rows of the super tile
    [t/2] (the [256] positions from [256*(t/2)]) for chunk [c] of a step [st] by one TMA im2col load
    ([wc_i2_load]) of the rounded NHWC input through the im2col tensor map [wc_i2_map]: corners [-PW], [-PH] and
    [PW - (KW-1)], [PH - (KH-1)*DH], so that the bounding box is the output extent; the base pixel is the super
    tile's first position; the im2col offsets are the tap [(kw, kh*DH)]; the channels are the chunk's 32.

    [wc_im2col_a_reads]: under the placement half of the h100@v0 TMA im2col premise ([tma_im2col_conformance],
    spec/target/TmaIm2col.v; adopted 2026-11-17, pending device validation), the word at every address the plan's
    A descriptor of a unit tile [2*t + half] and step [st] reads is the raw A word of the machine's unit instance
    ([wc_unit_a]): the input word of the slot's window at the step's term, or [+0] for a term in the padding. The
    weight box is a tiled TMA load, as in the other forms (a printer detail). So the operand tile is the existing
    stage's tile: under the machine guard (its fixed-point check) the image is the A part of [wc_staged]
    ([wc_im2col_a_staged]), the [wc_*] numerical theorems apply unchanged, and the stage relation
    [tf32-wgmma-conv-output-budget/v1] is the same.

    Hypotheses of the device side: the global words beyond the [N] images of the tensor map are [+0] (the machine
    reads the caller's words, and the view loads [+0] past its extent), and the tile starts below [N*OP]. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import Tf32Numerics TmaIm2col.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction WgmmaTf32Contraction WgmmaPresplitContraction
  WgmmaConvContraction.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaConvPlan WgmmaPresplitPlan.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.numerics Require Import WgmmaConvNumerics.
Import ListNotations.
Open Scope nat_scope.

(** ** The printed map and loads *)
Definition wc_i2_map s (images:nat) : im2col_map :=
  let ic:=wc_ic s in
  {|i2_channels:=Z.of_nat ic;i2_width:=Z.of_nat (tg_width s/ic);i2_height:=Z.of_nat (tg_height s);
    i2_images:=Z.of_nat images;
    i2_lower_w:=(-Z.of_nat (tg_pad_w s/ic))%Z;i2_lower_h:=(-Z.of_nat (tg_pad_h s))%Z;
    i2_upper_w:=(Z.of_nat (tg_pad_w s/ic)-Z.of_nat (wc_kw s-1))%Z;
    i2_upper_h:=(Z.of_nat (tg_pad_h s)-Z.of_nat ((wc_kh s-1)*tg_dilation_h s))%Z;
    i2_pixels:=256|}.
(** The load of step [st] of tile [t]: chunk [c = st/4] (tap [c / CPT], channel chunk [c mod CPT]) of the super
    tile [t/2], into the A rows of the step's ring stage. *)
Definition wc_i2_load s (base:Z) grid t st : im2col_load :=
  let c:=st/wc_stage_steps s in let tap:=c/wc_cpt s in let cc:=c mod wc_cpt s in
  let p0:=256*(t/2) in let op:=tg_out_plane s in let ow:=tg_out_w s in
  {|i2_dst:=wc_stage_base s base (wc_stage s grid t st);i2_c:=Z.of_nat (32*cc);
    i2_w:=(Z.of_nat ((p0 mod op) mod ow)-Z.of_nat (tg_pad_w s/wc_ic s))%Z;
    i2_h:=(Z.of_nat ((p0 mod op)/ow)-Z.of_nat (tg_pad_h s))%Z;i2_n:=Z.of_nat (p0/op);
    i2_off_w:=Z.of_nat (tap mod wc_kw s);i2_off_h:=Z.of_nat ((tap/wc_kw s)*tg_dilation_h s)|}.
(** The global words of the input, by element index. *)
Definition wc_i2_words (x:nat->Z) (e:Z) : Z := x (Z.to_nat e).

(** ** Facts of the shape *)
Record wc_i2_facts s := {
  wif_ic:0<wc_ic s; wif_ic32:wc_ic s mod 32=0; wif_cpt:wc_ic s=32*wc_cpt s;
  wif_w:tg_width s=(tg_width s/wc_ic s)*wc_ic s; wif_kw:tg_kernel_w s=wc_kw s*wc_ic s;
  wif_pw:tg_pad_w s=(tg_pad_w s/wc_ic s)*wc_ic s;
  wif_in:tg_in_channels s=1; wif_depth:tg_depth s=1; wif_kd:tg_kernel_d s=1; wif_pd:tg_pad_d s=0;
  wif_sh:tg_stride_h s=1; wif_dw:tg_dilation_w s=1; wif_sw:tg_stride_w s=wc_ic s;
  wif_steps:wc_stage_steps s=4; wif_slice:forall st,wc_slice s st=st mod 4; wif_sub:forall st,wc_sub s st=0;
  wif_halves:wc_halves s=4; wif_rowb:wc_row_bytes s=128%Z; wif_oc:tg_out_channels s=128 \/ tg_out_channels s=64 \/ tg_out_channels s=32;
  wif_ranges:wc_kw s-1<=15 /\ (wc_kh s-1)*tg_dilation_h s<=15 /\ tg_pad_w s/wc_ic s<=15 /\ tg_pad_h s<=15;
  wif_stage:(wc_stage_bytes s mod 1024=0)%Z /\ (0<wc_stage_bytes s)%Z;
  wif_sbytes:(32768<=wc_stage_bytes s)%Z; wif_im2col:wc_im2colb s=true; wif_tr:wc_tapreuseb s=false
}.
Lemma wc_i2_facts_of : forall s,wc_i2_shapeb s=true -> wc_im2colb s=true -> wc_i2_facts s.
Proof.
  intros s Sh I.
  unfold wc_i2_shapeb in Sh;repeat rewrite andb_true_iff in Sh.
  destruct Sh as [[[[[[[[[In D] Kd] Pd] Sh] Dw] Ic] Wm] Km] Pm].
  apply Nat.eqb_eq in In,D,Kd,Pd,Sh,Dw,Wm,Km,Pm;apply Nat.ltb_lt in Ic.
  pose proof I as I';unfold wc_im2colb in I';repeat rewrite andb_true_iff in I'.
  destruct I' as [[[[_ Tr] Ch] Oc] R].
  apply negb_true_iff in Tr.
  apply Nat.eqb_eq in Ch.
  assert (Ic32:wc_ic s mod 32=0) by (unfold wc_chunk in Ch;destruct (Nat.eqb_spec (wc_ic s mod 32) 0);[assumption|discriminate]).
  unfold wc_i2_rangesb in R;repeat rewrite andb_true_iff in R;destruct R as [[[R1 R2] R3] R4].
  apply Nat.leb_le in R1,R2,R3,R4.
  constructor;auto.
  - unfold wc_cpt;rewrite Ch;pose proof (Nat.div_mod_eq (wc_ic s) 32);lia.
  - pose proof (Nat.div_mod_eq (tg_width s) (wc_ic s));lia.
  - unfold wc_kw;pose proof (Nat.div_mod_eq (tg_kernel_w s) (wc_ic s));lia.
  - pose proof (Nat.div_mod_eq (tg_pad_w s) (wc_ic s));lia.
  - unfold wc_stage_steps,wc_chunks_per_stage,wc_chunk_steps;rewrite Ch;reflexivity.
  - assert (E1:wc_stage_steps s=4) by (unfold wc_stage_steps,wc_chunks_per_stage,wc_chunk_steps;rewrite Ch;reflexivity).
    assert (E2:wc_chunk_steps s=4) by (unfold wc_chunk_steps;rewrite Ch;reflexivity).
    intros st;unfold wc_slice;rewrite E1,E2;apply Nat.Div0.mod_mod.
  - assert (E1:wc_stage_steps s=4) by (unfold wc_stage_steps,wc_chunks_per_stage,wc_chunk_steps;rewrite Ch;reflexivity).
    assert (E2:wc_chunk_steps s=4) by (unfold wc_chunk_steps;rewrite Ch;reflexivity).
    intros st;unfold wc_sub;rewrite E1,E2;apply Nat.div_small,Nat.mod_upper_bound;lia.
  - unfold wc_halves;rewrite I;reflexivity.
  - unfold wc_row_bytes;rewrite Ch;reflexivity.
  - repeat rewrite orb_true_iff in Oc;destruct Oc as [[E|E]|E];apply Nat.eqb_eq in E;auto.
  - unfold wc_stage_bytes,wc_sub_bytes,wc_chunks_per_stage,wc_a_rows,wc_row_bytes;rewrite I,Ch;cbn [Nat.eqb].
    repeat rewrite orb_true_iff in Oc;destruct Oc as [[E|E]|E];apply Nat.eqb_eq in E;rewrite E;split;reflexivity.
  - unfold wc_stage_bytes,wc_sub_bytes,wc_chunks_per_stage,wc_a_rows,wc_row_bytes;rewrite I,Ch;cbn [Nat.eqb].
    repeat rewrite orb_true_iff in Oc;destruct Oc as [[E|E]|E];apply Nat.eqb_eq in E;rewrite E;lia.
Qed.

(** The facts of the im2col plan alone: they need no fact of the shape's geometry beyond a positive channel count, so
    they hold for every shape whose plan is the im2col form, a 2D one ([wc_i2_facts]) or a volumetric one
    (analyses/numerics/WgmmaConv3dIm2col.v). The descriptor and term lemmas below take only these. *)
Record wc_i2_plan_facts s := {
  wipf_ic:0<wc_ic s; wipf_ic32:wc_ic s mod 32=0; wipf_cpt:wc_ic s=32*wc_cpt s;
  wipf_steps:wc_stage_steps s=4; wipf_slice:forall st,wc_slice s st=st mod 4; wipf_sub:forall st,wc_sub s st=0;
  wipf_halves:wc_halves s=4; wipf_rowb:wc_row_bytes s=128%Z; wipf_oc:tg_out_channels s=128 \/ tg_out_channels s=64 \/ tg_out_channels s=32;
  wipf_stage:(wc_stage_bytes s mod 1024=0)%Z /\ (0<wc_stage_bytes s)%Z;
  wipf_sbytes:(32768<=wc_stage_bytes s)%Z; wipf_tr:wc_tapreuseb s=false
}.
Lemma wc_i2_plan_facts_of : forall s,0<wc_ic s -> wc_im2colb s=true -> wc_i2_plan_facts s.
Proof.
  intros s Ic I.
  pose proof I as I';unfold wc_im2colb in I';repeat rewrite andb_true_iff in I'.
  destruct I' as [[[[_ Tr] Ch] Oc] _].
  apply negb_true_iff in Tr.
  apply Nat.eqb_eq in Ch.
  assert (Ic32:wc_ic s mod 32=0) by (unfold wc_chunk in Ch;destruct (Nat.eqb_spec (wc_ic s mod 32) 0);[assumption|discriminate]).
  assert (E1:wc_stage_steps s=4) by (unfold wc_stage_steps,wc_chunks_per_stage,wc_chunk_steps;rewrite Ch;reflexivity).
  assert (E2:wc_chunk_steps s=4) by (unfold wc_chunk_steps;rewrite Ch;reflexivity).
  constructor;auto.
  - unfold wc_cpt;rewrite Ch;pose proof (Nat.div_mod_eq (wc_ic s) 32);lia.
  - intros st;unfold wc_slice;rewrite E1,E2;apply Nat.Div0.mod_mod.
  - intros st;unfold wc_sub;rewrite E1,E2;apply Nat.div_small,Nat.mod_upper_bound;lia.
  - unfold wc_halves;rewrite I;reflexivity.
  - unfold wc_row_bytes;rewrite Ch;reflexivity.
  - repeat rewrite orb_true_iff in Oc;destruct Oc as [[E|E]|E];apply Nat.eqb_eq in E;auto.
  - unfold wc_stage_bytes,wc_sub_bytes,wc_chunks_per_stage,wc_a_rows,wc_row_bytes;rewrite I,Ch;cbn [Nat.eqb].
    repeat rewrite orb_true_iff in Oc;destruct Oc as [[E|E]|E];apply Nat.eqb_eq in E;rewrite E;split;reflexivity.
  - unfold wc_stage_bytes,wc_sub_bytes,wc_chunks_per_stage,wc_a_rows,wc_row_bytes;rewrite I,Ch;cbn [Nat.eqb].
    repeat rewrite orb_true_iff in Oc;destruct Oc as [[E|E]|E];apply Nat.eqb_eq in E;rewrite E;lia.
Qed.
Lemma wc_i2_plan_of : forall s,wc_i2_facts s -> wc_i2_plan_facts s.
Proof. intros s F;exact (wc_i2_plan_facts_of s (wif_ic s F) (wif_im2col s F)). Qed.

(** ** Arithmetic *)
Lemma wc_i2_div_mod_mul : forall p a b,0<a -> 0<b -> (p mod (b*a))/a=(p/a) mod b.
Proof.
  intros p a b A B.
  rewrite (Nat.mul_comm b a),Nat.Div0.mod_mul_r.
  replace (p mod a+a*((p/a) mod b)) with (p mod a+((p/a) mod b)*a) by lia.
  rewrite Nat.div_add by lia;rewrite Nat.div_small by (apply Nat.mod_upper_bound;lia);lia.
Qed.

(** The term [8*st + kk] of a step: tap [(st/4)/CPT] and channel [32*((st/4) mod CPT) + 8*(st mod 4) + kk]. *)
Lemma wc_i2_term : forall s st kk,wc_i2_plan_facts s -> kk<8 ->
  8*st+kk=(st/4/wc_cpt s)*wc_ic s+(32*((st/4) mod wc_cpt s)+8*(st mod 4)+kk) /\
  32*((st/4) mod wc_cpt s)+8*(st mod 4)+kk<wc_ic s.
Proof.
  intros s st kk F K.
  pose proof (wipf_cpt s F) as Cpt;pose proof (wipf_ic s F) as Ic.
  assert (Cp:0<wc_cpt s) by lia.
  pose proof (Nat.div_mod_eq st 4);pose proof (Nat.mod_upper_bound st 4 ltac:(lia)).
  pose proof (Nat.div_mod_eq (st/4) (wc_cpt s));pose proof (Nat.mod_upper_bound (st/4) (wc_cpt s) ltac:(lia)).
  rewrite Cpt;split;nia.
Qed.

(** ** The output extents of the NHWC form are the bounding box *)
Lemma wc_i2_out_w : forall s,wc_i2_facts s -> tg_shape_validb s=true ->
  Z.of_nat (tg_out_w s)=(Z.of_nat (tg_width s/wc_ic s)+2*Z.of_nat (tg_pad_w s/wc_ic s)-Z.of_nat (wc_kw s-1))%Z /\
  wc_kw s-1<=tg_width s/wc_ic s+2*(tg_pad_w s/wc_ic s).
Proof.
  intros s F V.
  pose proof (wif_ic s F) as Ic;pose proof (wif_w s F) as Wd;pose proof (wif_kw s F) as Kw;pose proof (wif_pw s F) as Pw.
  pose proof (wif_dw s F) as Dw;pose proof (wif_sw s F) as Sw.
  unfold tg_shape_validb in V;repeat rewrite andb_true_iff in V.
  destruct V as [[[[[[[_ _] _] _] _] _] AxW] _].
  unfold tg_axis_validb in AxW;repeat rewrite andb_true_iff in AxW.
  destruct AxW as [[[[[[K0 _] _] _] Fit] _] _];apply Nat.ltb_lt in K0;apply Nat.leb_le in Fit.
  set (W:=tg_width s/wc_ic s) in *;set (KW:=wc_kw s) in *;set (PW:=tg_pad_w s/wc_ic s) in *;set (IC:=wc_ic s) in *.
  unfold tg_out_w,tg_axis_out;rewrite Dw,Sw,Wd,Kw,Pw in *;fold IC.
  assert (KWp:0<KW) by nia.
  assert (Fit':KW<=W+2*PW) by nia.
  replace (W*IC+2*(PW*IC)-1*(KW*IC-1)-1) with ((W+2*PW-KW)*IC) by nia.
  rewrite Nat.div_mul by lia.
  split;lia.
Qed.
Lemma wc_i2_out_h : forall s,wc_i2_facts s -> tg_shape_validb s=true ->
  Z.of_nat (tg_out_h s)=(Z.of_nat (tg_height s)+2*Z.of_nat (tg_pad_h s)-Z.of_nat ((wc_kh s-1)*tg_dilation_h s))%Z /\
  (wc_kh s-1)*tg_dilation_h s<tg_height s+2*tg_pad_h s.
Proof.
  intros s F V.
  pose proof (wif_sh s F) as Sh.
  unfold tg_shape_validb in V;repeat rewrite andb_true_iff in V.
  destruct V as [[[[[[[_ _] _] _] _] AxH] _] _].
  unfold tg_axis_validb in AxH;repeat rewrite andb_true_iff in AxH.
  destruct AxH as [[[[[[K0 _] _] _] Fit] _] _];apply Nat.ltb_lt in K0;apply Nat.leb_le in Fit.
  unfold tg_out_h,tg_axis_out,wc_kh;rewrite Sh,Nat.div_1_r.
  rewrite (Nat.mul_comm (tg_kernel_h s-1)).
  split;lia.
Qed.
Lemma wc_i2_out_d : forall s,wc_i2_facts s -> tg_shape_validb s=true -> tg_out_d s=1.
Proof.
  intros s F V.
  unfold tg_shape_validb in V;repeat rewrite andb_true_iff in V.
  destruct V as [[[[[[[_ _] _] _] AxD] _] _] _].
  unfold tg_axis_validb in AxD;repeat rewrite andb_true_iff in AxD.
  destruct AxD as [[[[[[_ S0] _] _] _] _] _];apply Nat.ltb_lt in S0.
  unfold tg_out_d,tg_axis_out;rewrite (wif_depth s F),(wif_kd s F),(wif_pd s F).
  replace (1+2*0-tg_dilation_d s*(1-1)-1) with 0 by lia;rewrite Nat.Div0.div_0_l;reflexivity.
Qed.

(** ** The A words the im2col loads place *)
(** Row [R] of the load of tile [t] is the slot [R - 64*(2*(t mod 2))] of tile [t] for the rows of its halves. *)
Lemma wc_i2_row_pixel : forall t half m,half<2 -> m<64 ->
  256*(t/2)+(64*(2*(t mod 2)+half)+m)=wc_slot_pixel t (64*half+m).
Proof. intros t half m H M;unfold wc_slot_pixel;pose proof (Nat.div_mod_eq t 2);lia. Qed.

Lemma wc_i2_unit_mod : forall t half,half<2 -> (2*t+half) mod 4=2*(t mod 2)+half.
Proof.
  intros t half H;pose proof (Nat.div_mod_eq t 2);pose proof (Nat.mod_upper_bound t 2 ltac:(lia)).
  replace (2*t+half) with ((2*(t mod 2)+half)+(t/2)*4) by lia.
  rewrite Nat.Div0.mod_add;apply Nat.mod_small;lia.
Qed.

(** The address the A descriptor reads is the placement address of the load's row and channel. *)
Lemma wc_i2_address : forall s grid base t half st m kk,wc_i2_plan_facts s -> wc_base_validb s base=true -> half<2 ->
  m<64 -> kk<8 ->
  wg_k_address (wc_a_descriptor s grid base (wc_unit_tile t half) st) m kk=
  i2_address (wc_i2_load s base grid t st) (Z.of_nat (64*(2*(t mod 2)+half)+m)) (Z.of_nat (8*(st mod 4)+kk)).
Proof.
  intros s grid base t half st m kk F V H M K.
  destruct (wc_base_valid_facts s base V) as [B0 [BA _]].
  unfold wg_k_address,i2_address,wc_a_descriptor,wc_unit_tile,wc_i2_load;cbn [wg_start wg_stride wg_swizzle_mode i2_dst].
  rewrite (wipf_slice s F),(wipf_sub s F),(wipf_halves s F),(wipf_rowb s F).
  assert (Sw:wc_swizzle s=WgSwizzle128) by (unfold wc_swizzle;rewrite (proj1 (Nat.eqb_eq (wc_chunk s) 32));[reflexivity|];
    unfold wc_chunk;rewrite (proj2 (Nat.eqb_eq _ _) (wipf_ic32 s F));reflexivity).
  unfold wg_linear_address;cbn [wg_start wg_stride wg_swizzle_mode wg_leading];rewrite Sw;cbn [wg_swizzle_bits wg_swizzle_width].
  replace ((2*t+half)/2) with t by (pose proof (Nat.div_mod_eq (2*t+half) 2);
    replace (2*t+half) with (half+t*2) by lia;rewrite Nat.div_add by lia;rewrite Nat.div_small by lia;lia).
  rewrite (wc_i2_unit_mod t half H).
  set (S:=wc_stage_base s base (wc_stage s grid t st)).
  assert (SA:(S mod 1024=0)%Z).
  { destruct (wipf_stage s F) as [SB _].
    unfold S,wc_stage_base;rewrite Z.add_mod,BA,Z.mul_mod,SB,Z.mul_0_r by lia;reflexivity. }
  set (u:=2*(t mod 2)+half).
  assert (Start:(16*((S+Z.of_nat 0*wc_sub_bytes s+64*128*Z.of_nat u+32*Z.of_nat (st mod 4))/16)=
    S+64*128*Z.of_nat u+32*Z.of_nat (st mod 4))%Z).
  { rewrite Z.mul_0_l,Z.add_0_r.
    assert (Sk:(S=1024*(S/1024))%Z) by (pose proof (Z.div_mod S 1024 ltac:(lia));lia).
    rewrite Sk;replace (1024*(S/1024)+64*128*Z.of_nat u+32*Z.of_nat (st mod 4))%Z with
      ((64*(S/1024)+512*Z.of_nat u+2*Z.of_nat (st mod 4))*16)%Z by lia.
    rewrite Z.div_mul by lia;lia. }
  f_equal.
  rewrite Start.
  replace (16*(8*128/16))%Z with 1024%Z by reflexivity.
  change (wg_swizzle_width WgSwizzle128) with 128%Z.
  pose proof (Nat.div_mod_eq m 8);pose proof (Nat.mod_upper_bound m 8 ltac:(lia)).
  rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul.
  assert (Z.of_nat m=Z.of_nat (m/8)*8+Z.of_nat (m mod 8))%Z by lia.
  lia.
Qed.

(** The shape's terms: [K = KH*KW*IC], a multiple of [32], so the unit's depth is [K] and every step's terms are
    terms of the source. *)
Lemma wc_i2_terms : forall s,wc_i2_facts s -> tg_terms s=wc_kh s*wc_kw s*wc_ic s /\ wc_depth s=tg_terms s.
Proof.
  intros s F.
  assert (T:tg_terms s=wc_kh s*wc_kw s*wc_ic s).
  { unfold tg_terms,tg_taps,wc_kh;rewrite (wif_in s F),(wif_kd s F),(wif_kw s F);lia. }
  split;[exact T|].
  unfold wc_depth,tg_steps;rewrite T.
  pose proof (wif_cpt s F) as Cpt.
  replace (wc_kh s*wc_kw s*wc_ic s+7) with (7+(4*wc_kh s*wc_kw s*wc_cpt s)*8) by (rewrite Cpt;lia).
  rewrite Nat.div_add by lia;rewrite Nat.div_small by lia;rewrite Cpt;lia.
Qed.

(** The term coordinates of the step's term [k = tap*IC + ic]. *)
Lemma wc_i2_coordinates : forall s tap ic,wc_i2_facts s -> tap<wc_kh s*wc_kw s -> ic<wc_ic s ->
  let k:=tap*wc_ic s+ic in
  tg_term_kh s k=tap/wc_kw s /\ tg_term_kw s k=(tap mod wc_kw s)*wc_ic s+ic /\ tg_term_kd s k=0 /\
  tg_term_channel s k=0.
Proof.
  intros s tap ic F Tap Ic k.
  pose proof (wif_ic s F) as IcP;pose proof (wif_kw s F) as Kw.
  assert (KwP:0<wc_kw s) by (destruct (wc_kw s);lia).
  assert (Taps:tg_taps s=wc_kh s*(wc_kw s*wc_ic s)) by (unfold tg_taps,wc_kh;rewrite (wif_kd s F),Kw;lia).
  assert (Klt:k<tg_taps s) by (unfold k;rewrite Taps;nia).
  assert (Km:k mod tg_taps s=k) by (apply Nat.mod_small;exact Klt).
  pose proof (Nat.div_mod_eq tap (wc_kw s));pose proof (Nat.mod_upper_bound tap (wc_kw s) ltac:(lia)).
  assert (Kd:k/(wc_kw s*wc_ic s)=tap/wc_kw s).
  { symmetry;apply (Nat.div_unique k _ _ ((tap mod wc_kw s)*wc_ic s+ic));[nia|unfold k;nia]. }
  assert (Kmd:k mod (wc_kw s*wc_ic s)=(tap mod wc_kw s)*wc_ic s+ic).
  { symmetry;apply (Nat.mod_unique k _ (tap/wc_kw s));[nia|unfold k;nia]. }
  assert (Kh:tap/wc_kw s<wc_kh s) by (apply Nat.Div0.div_lt_upper_bound;nia).
  unfold tg_term_kh,tg_term_kw,tg_term_kd,tg_term_channel;rewrite Km,Kw,Kd,Kmd.
  rewrite (Nat.mod_small (tap/wc_kw s)) by exact Kh.
  rewrite (Nat.div_small (tap/wc_kw s) (tg_kernel_h s)) by exact Kh.
  rewrite (Nat.div_small k (tg_taps s)) by exact Klt.
  repeat split;reflexivity.
Qed.

(** Comparisons of the device's coordinates (Z) and the machine's padded coordinates (nat). *)
Lemma i2_nat_ltb : forall a b,(Z.of_nat a<?Z.of_nat b)%Z=(a<?b).
Proof. intros a b;destruct (Z.ltb_spec (Z.of_nat a) (Z.of_nat b)),(Nat.ltb_spec a b);lia. Qed.
Lemma i2_leb_lower : forall a p d,(0<=?-Z.of_nat p+Z.of_nat a+Z.of_nat d)%Z=(p<=?a+d).
Proof. intros a p d;destruct (Z.leb_spec 0 (-Z.of_nat p+Z.of_nat a+Z.of_nat d)),(Nat.leb_spec p (a+d));lia. Qed.
Lemma i2_ltb_upper : forall a p d e,(-Z.of_nat p+Z.of_nat a+Z.of_nat d<?Z.of_nat e)%Z=(a+d<?p+e).
Proof. intros a p d e;destruct (Z.ltb_spec (-Z.of_nat p+Z.of_nat a+Z.of_nat d) (Z.of_nat e)),(Nat.ltb_spec (a+d) (p+e));lia. Qed.
Lemma i2_width_leb : forall p a d c ic,0<c -> ic<c -> (p*c<=?a*c+(d*c+ic))=(p<=?a+d).
Proof. intros p a d c ic C I;destruct (Nat.leb_spec (p*c) (a*c+(d*c+ic))),(Nat.leb_spec p (a+d));nia. Qed.
Lemma i2_width_ltb : forall p a d w c ic,0<c -> ic<c -> (a*c+(d*c+ic)<?p*c+w*c)=(a+d<?p+w).
Proof. intros p a d w c ic C I;destruct (Nat.ltb_spec (a*c+(d*c+ic)) (p*c+w*c)),(Nat.ltb_spec (a+d) (p+w));nia. Qed.

Lemma i2_index : forall b h hh w ww c ic,
  Z.to_nat (((Z.of_nat b*Z.of_nat h+Z.of_nat hh)*Z.of_nat w+Z.of_nat ww)*Z.of_nat c+Z.of_nat ic)=
  b*(h*(w*c))+hh*(w*c)+(ww*c+ic).
Proof.
  intros;rewrite <-Nat2Z.id;f_equal;rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul;ring.
Qed.

(** The word a load places at row [R] and channel [c] of the slot's step is the machine's raw A word. *)
Lemma wc_i2_value : forall s N grid base rows x t half st m kk,
  wc_i2_facts s -> tg_shape_validb s=true -> half<2 -> m<64 -> kk<8 -> st<tg_steps s ->
  wc_slot_liveb s wc_i2_geometry rows t (64*half+m)=true ->
  (forall e,N*tg_plane s<=e -> x e=0%Z) ->
  i2_value (wc_i2_map s N) (wc_i2_words x) (wc_i2_load s base grid t st)
    (Z.of_nat (64*(2*(t mod 2)+half)+m)) (Z.of_nat (8*(st mod 4)+kk))=
  wc_unit_a s wc_i2_geometry rows x t half (wg_index (wc_unit_shape s) m (8*st+kk)).
Proof.
  intros s N grid base rows x t half st m kk F V H M K St Live Beyond.
  destruct (wc_i2_terms s F) as [Terms Depth].
  destruct (wc_i2_term s st kk (wc_i2_plan_of s F) K) as [Kt Ict].
  set (tap:=st/4/wc_cpt s) in *;set (ic:=32*((st/4) mod wc_cpt s)+8*(st mod 4)+kk) in *.
  pose proof (wif_ic s F) as IcP.
  assert (KLt:8*st+kk<tg_terms s).
  { unfold tg_steps in St;rewrite Terms in *.
    pose proof (wif_cpt s F) as Cpt.
    assert (E:(wc_kh s*wc_kw s*wc_ic s+7)/8=4*wc_kh s*wc_kw s*wc_cpt s).
    { replace (wc_kh s*wc_kw s*wc_ic s+7) with (7+(4*wc_kh s*wc_kw s*wc_cpt s)*8) by (rewrite Cpt;lia).
      rewrite Nat.div_add by lia;rewrite Nat.div_small by lia;lia. }
    rewrite E in St;rewrite Cpt;lia. }
  assert (TapLt:tap<wc_kh s*wc_kw s) by (rewrite Terms in KLt;nia).
  destruct (wc_i2_coordinates s tap ic F TapLt Ict) as [Kh [Kw [Kd Kc]]].
  rewrite <-Kt in Kh,Kw,Kd,Kc.
  rewrite wc_unit_a_at by (try exact Live;rewrite Depth;lia).
  unfold wc_slot_batch,wc_slot_oh,wc_slot_ow;cbn [wc_i2_geometry wc_linear].
  rewrite <-(wc_i2_row_pixel t half m H M).
  set (R:=64*(2*(t mod 2)+half)+m) in *.
  set (p0:=256*(t/2)) in *.
  destruct (wc_i2_out_w s F V) as [OWz OWle];destruct (wc_i2_out_h s F V) as [OHz OHle];pose proof (wc_i2_out_d s F V) as OD.
  assert (OP:tg_out_plane s=tg_out_h s*tg_out_w s) by (unfold tg_out_plane;rewrite OD;lia).
  assert (OWp:0<tg_out_w s) by (unfold tg_out_w,tg_axis_out;lia).
  assert (OHp:0<tg_out_h s) by (unfold tg_out_h,tg_axis_out;lia).
  set (OW:=tg_out_w s) in *;set (OH:=tg_out_h s) in *.
  assert (Ohv:(p0+R) mod tg_out_plane s/OW=((p0+R)/OW) mod OH) by (rewrite OP;apply wc_i2_div_mod_mul;lia).
  rewrite Ohv.
  assert (Lin:((Z.of_nat (p0/tg_out_plane s)*(Z.of_nat (tg_height s)+
      (Z.of_nat (tg_pad_h s)-Z.of_nat ((wc_kh s-1)*tg_dilation_h s))-(-Z.of_nat (tg_pad_h s)))+
      (Z.of_nat ((p0 mod tg_out_plane s)/OW)-Z.of_nat (tg_pad_h s)-(-Z.of_nat (tg_pad_h s))))*
      (Z.of_nat (tg_width s/wc_ic s)+(Z.of_nat (tg_pad_w s/wc_ic s)-Z.of_nat (wc_kw s-1))-(-Z.of_nat (tg_pad_w s/wc_ic s)))+
      (Z.of_nat ((p0 mod tg_out_plane s) mod OW)-Z.of_nat (tg_pad_w s/wc_ic s)-(-Z.of_nat (tg_pad_w s/wc_ic s)))+
      Z.of_nat R=Z.of_nat (p0+R))%Z).
  { replace (Z.of_nat (tg_height s)+(Z.of_nat (tg_pad_h s)-Z.of_nat ((wc_kh s-1)*tg_dilation_h s))-(-Z.of_nat (tg_pad_h s)))%Z
      with (Z.of_nat OH) by lia.
    replace (Z.of_nat (tg_width s/wc_ic s)+(Z.of_nat (tg_pad_w s/wc_ic s)-Z.of_nat (wc_kw s-1))-(-Z.of_nat (tg_pad_w s/wc_ic s)))%Z
      with (Z.of_nat OW) by lia.
    pose proof (Nat.div_mod_eq p0 (tg_out_plane s));pose proof (Nat.div_mod_eq (p0 mod tg_out_plane s) OW).
    rewrite OP in *.
    nia. }
  unfold i2_value,i2_element,i2_pixel_n,i2_pixel_h,i2_pixel_w,i2_linear,i2_box_w,i2_box_h,wc_i2_map,wc_i2_load,wc_i2_words;
    cbn [i2_channels i2_width i2_height i2_images i2_lower_w i2_lower_h i2_upper_w i2_upper_h i2_n i2_h i2_w i2_c i2_off_w
      i2_off_h i2_dst].
  change (256*(t/2)) with p0;change (tg_out_w s) with OW.
  rewrite (wif_steps s F);fold tap.
  rewrite Lin.
  assert (BW:(Z.of_nat (tg_width s/wc_ic s)+(Z.of_nat (tg_pad_w s/wc_ic s)-Z.of_nat (wc_kw s-1))-
    (-Z.of_nat (tg_pad_w s/wc_ic s)))%Z=Z.of_nat OW) by lia.
  assert (BH:(Z.of_nat (tg_height s)+(Z.of_nat (tg_pad_h s)-Z.of_nat ((wc_kh s-1)*tg_dilation_h s))-
    (-Z.of_nat (tg_pad_h s)))%Z=Z.of_nat OH) by lia.
  rewrite BW,BH.
  rewrite <-Nat2Z.inj_mul,<-!Nat2Z.inj_div,<-!Nat2Z.inj_mod,<-OP.
  unfold wc_virtual_raw,wc_insideb,wc_spread_d,wc_spread_h,wc_spread_w,tg_input_at,tg_axis_inb.
  rewrite Kh,Kw,Kd,Kc,(proj2 (Nat.ltb_lt _ _) KLt).
  pose proof (wif_w s F) as Wd;pose proof (wif_pw s F) as Pw.
  set (W:=tg_width s/wc_ic s) in *;set (PW:=tg_pad_w s/wc_ic s) in *.
  rewrite (wif_sh s F),(wif_sw s F),(wif_dw s F),(wif_pd s F),(wif_in s F),(wif_depth s F),Wd,Pw,Nat.mul_1_r,Nat.mul_1_r.
  set (b:=(p0+R)/tg_out_plane s);set (oh:=((p0+R)/OW) mod OH);set (ow:=(p0+R) mod OW).
  set (kh:=tap/wc_kw s);set (kw:=tap mod wc_kw s).
  rewrite i2_leb_lower,i2_ltb_upper,i2_leb_lower,i2_ltb_upper,i2_nat_ltb.
  rewrite (i2_width_leb PW ow kw (wc_ic s) ic IcP Ict),(i2_width_ltb PW ow kw W (wc_ic s) ic IcP Ict).
  replace ((0<=?0*tg_dilation_d s) && (0*tg_dilation_d s<?0+1)) with true by (rewrite Nat.mul_0_l;reflexivity).
  assert (Plane:tg_plane s=tg_height s*(W*wc_ic s)) by (unfold tg_plane;rewrite (wif_depth s F),Wd;lia).
  rewrite Plane.
  destruct (b<?N) eqn:BN,(tg_pad_h s<=?oh+kh*tg_dilation_h s) eqn:H1,(oh+kh*tg_dilation_h s<?tg_pad_h s+tg_height s) eqn:H2,
    (PW<=?ow+kw) eqn:W1,(ow+kw<?PW+W) eqn:W2;cbn [andb];try reflexivity.
  - apply Nat.ltb_lt in BN,H2,W2;apply Nat.leb_le in H1,W1.
    f_equal.
    assert (Eh:(-Z.of_nat (tg_pad_h s)+Z.of_nat oh+Z.of_nat (kh*tg_dilation_h s))%Z=
      Z.of_nat (oh+kh*tg_dilation_h s-tg_pad_h s)) by lia.
    assert (Ew:(-Z.of_nat PW+Z.of_nat ow+Z.of_nat kw)%Z=Z.of_nat (ow+kw-PW)) by lia.
    rewrite Eh,Ew,<-Z.add_assoc,<-Nat2Z.inj_add.
    fold ic.
    rewrite i2_index.
    assert (Pw':PW*wc_ic s<=(ow+kw)*wc_ic s) by (apply Nat.mul_le_mono_r;lia).
    assert (Sub:ow*wc_ic s+(kw*wc_ic s+ic)-PW*wc_ic s=(ow+kw-PW)*wc_ic s+ic).
    { rewrite Nat.mul_sub_distr_r,Nat.mul_add_distr_r in *;lia. }
    rewrite Sub;replace (0*tg_dilation_d s-0) with 0 by lia;lia.
  - apply Nat.ltb_ge in BN.
    symmetry;apply Beyond.
    rewrite Nat.mul_1_r,Nat.add_0_r.
    assert (N*(tg_height s*(W*wc_ic s))<=b*(tg_height s*(W*wc_ic s))) by (apply Nat.mul_le_mono_r;lia).
    rewrite Plane;eapply Nat.le_trans;[exact H0|];rewrite <-!Nat.add_assoc;apply Nat.le_add_r.
Qed.

(** ** The printed map and loads are in the premise's class *)
Lemma wc_i2_map_valid : forall s N,wc_i2_facts s -> tg_shape_validb s=true -> 0<N ->
  i2_map_validb (wc_i2_map s N)=true.
Proof.
  intros s N F V Np.
  destruct (wc_i2_out_w s F V) as [OWz _];destruct (wc_i2_out_h s F V) as [OHz _].
  assert (OWp:0<tg_out_w s) by (unfold tg_out_w,tg_axis_out;lia).
  assert (OHp:0<tg_out_h s) by (unfold tg_out_h,tg_axis_out;lia).
  pose proof (wif_ic s F) as Ic;pose proof (wif_ic32 s F) as Ic32;pose proof (wif_w s F) as Wd.
  destruct (wif_ranges s F) as [R1 [R2 [R3 R4]]].
  assert (Ic32':32<=wc_ic s) by (pose proof (Nat.div_mod_eq (wc_ic s) 32);lia).
  assert (Wp:0<tg_width s/wc_ic s).
  { unfold tg_shape_validb in V;repeat rewrite andb_true_iff in V.
    destruct V as [[[[[[[_ _] _] _] _] _] AxW] _];unfold tg_axis_validb in AxW;repeat rewrite andb_true_iff in AxW.
    destruct AxW as [[[[[[_ _] _] P] _] _] _];apply Nat.ltb_lt in P;nia. }
  assert (Hp:0<tg_height s).
  { unfold tg_shape_validb in V;repeat rewrite andb_true_iff in V.
    destruct V as [[[[[[[_ _] _] _] _] AxH] _] _];unfold tg_axis_validb in AxH;repeat rewrite andb_true_iff in AxH.
    destruct AxH as [[[[[[_ _] _] P] _] _] _];apply Nat.ltb_lt in P;lia. }
  unfold i2_map_validb,i2_cornerb,i2_box_w,i2_box_h,wc_i2_map;cbn [i2_channels i2_width i2_height i2_images i2_lower_w
    i2_lower_h i2_upper_w i2_upper_h i2_pixels].
  repeat rewrite andb_true_iff;repeat split;
    first [apply Z.leb_le|apply Z.ltb_lt|apply Z.eqb_eq];try lia.
  - replace 32%Z with (Z.of_nat 32) by reflexivity;rewrite <-Nat2Z.inj_mod,Ic32;reflexivity.
  - pose proof (Nat2Z.is_nonneg ((wc_kh s-1)*tg_dilation_h s));lia.
Qed.

Lemma wc_i2_load_valid : forall s N grid base t st,wc_i2_facts s -> tg_shape_validb s=true -> wc_base_validb s base=true ->
  st<tg_steps s -> 128*t<N*tg_out_plane s -> i2_load_validb (wc_i2_map s N) (wc_i2_load s base grid t st)=true.
Proof.
  intros s N grid base t st F V B St Tl.
  destruct (wc_base_valid_facts s base B) as [B0 [BA Fit]].
  destruct (wc_i2_out_w s F V) as [OWz _];destruct (wc_i2_out_h s F V) as [OHz _];pose proof (wc_i2_out_d s F V) as OD.
  assert (OP:tg_out_plane s=tg_out_h s*tg_out_w s) by (unfold tg_out_plane;rewrite OD;lia).
  assert (OWp:0<tg_out_w s) by (unfold tg_out_w,tg_axis_out;lia).
  assert (OHp:0<tg_out_h s) by (unfold tg_out_h,tg_axis_out;lia).
  pose proof (wif_ic s F) as Ic;pose proof (wif_cpt s F) as Cpt;destruct (wif_ranges s F) as [R1 [R2 [R3 R4]]].
  destruct (wif_stage s F) as [SB SBp].
  destruct (wc_i2_terms s F) as [Terms Depth].
  assert (Cp:0<wc_cpt s) by lia.
  (* the tap of the step *)
  assert (TapLt:st/4/wc_cpt s<wc_kh s*wc_kw s).
  { destruct (wc_i2_term s st 0 (wc_i2_plan_of s F) ltac:(lia)) as [Kt _].
    assert (KLt:8*st<tg_terms s).
    { unfold tg_steps in St;rewrite Terms in *.
      assert (E:(wc_kh s*wc_kw s*wc_ic s+7)/8=4*wc_kh s*wc_kw s*wc_cpt s).
      { replace (wc_kh s*wc_kw s*wc_ic s+7) with (7+(4*wc_kh s*wc_kw s*wc_cpt s)*8) by (rewrite Cpt;lia).
        rewrite Nat.div_add by lia;rewrite Nat.div_small by lia;lia. }
      rewrite E in St;rewrite Cpt;lia. }
    rewrite Terms in KLt;nia. }
  assert (KwP:0<wc_kw s) by (destruct (wc_kw s);lia).
  assert (KhLt:st/4/wc_cpt s/wc_kw s<wc_kh s) by (apply Nat.Div0.div_lt_upper_bound;nia).
  assert (KhD:(st/4/wc_cpt s/wc_kw s)*tg_dilation_h s<=15).
  { apply (Nat.le_trans _ ((wc_kh s-1)*tg_dilation_h s));[apply Nat.mul_le_mono_r;lia|lia]. }
  assert (KwD:(st/4/wc_cpt s) mod wc_kw s<=15) by (pose proof (Nat.mod_upper_bound (st/4/wc_cpt s) (wc_kw s) ltac:(lia));lia).
  (* the stage *)
  assert (Stage:wc_stage s grid t st<wc_stages s) by (unfold wc_stage;apply Nat.mod_upper_bound;
    unfold wc_stages;destruct (wc_im2colb s);[destruct (Nat.eqb _ 128)|destruct (Nat.eqb _ 2);[destruct (Nat.eqb _ 128)|
      destruct (wc_storesb s)]];lia).
  assert (Ring:wc_ring_bytes s=(Z.of_nat (wc_stages s)*wc_stage_bytes s)%Z)
    by (unfold wc_ring_bytes;rewrite (wif_tr s F);reflexivity).
  pose proof (wif_sbytes s F) as Ab.
  (* the base pixel *)
  set (p0:=256*(t/2)).
  assert (P0:p0<N*tg_out_plane s) by (unfold p0;pose proof (Nat.div_mod_eq t 2);lia).
  assert (OPp:0<tg_out_plane s) by (rewrite OP;nia).
  assert (Q0:p0 mod tg_out_plane s<tg_out_plane s) by (apply Nat.mod_upper_bound;lia).
  assert (Oh0:(p0 mod tg_out_plane s)/tg_out_w s<tg_out_h s) by (apply Nat.Div0.div_lt_upper_bound;rewrite OP in Q0|-*;nia).
  assert (Ow0:(p0 mod tg_out_plane s) mod tg_out_w s<tg_out_w s) by (apply Nat.mod_upper_bound;lia).
  assert (N0:p0/tg_out_plane s<N) by (apply Nat.Div0.div_lt_upper_bound;nia).
  assert (Cc:(st/wc_stage_steps s) mod wc_cpt s<wc_cpt s) by (apply Nat.mod_upper_bound;lia).
  unfold i2_load_validb,i2_offsetb,i2_tx_bytes,i2_box_w,i2_box_h,wc_i2_map,wc_i2_load;cbn [i2_dst i2_c i2_w i2_h i2_n i2_off_w
    i2_off_h i2_channels i2_width i2_height i2_images i2_lower_w i2_lower_h i2_upper_w i2_upper_h i2_pixels].
  rewrite (wif_steps s F) in *.
  repeat rewrite andb_true_iff;repeat split;first [apply Z.leb_le|apply Z.ltb_lt|apply Z.eqb_eq];
    unfold wc_stage_base in *;try lia.
  - rewrite Z.add_mod,BA,Z.mul_mod,SB,Z.mul_0_r by lia;reflexivity.
  - assert (Z.of_nat (wc_stage s grid t st)+1<=Z.of_nat (wc_stages s))%Z by lia.
    rewrite Ring in Fit;nia.
  - rewrite Nat2Z.inj_mul,Z.mul_comm,Z_mod_mult;reflexivity.
  - change (256*(t/2)) with p0;lia.
  - change (256*(t/2)) with p0;pose proof (Nat2Z.is_nonneg ((wc_kh s-1)*tg_dilation_h s));lia.
  - change (256*(t/2)) with p0;lia.
Qed.

Lemma wc_unit_steps_im2col : forall s,wg_steps (wc_unit_shape s)=tg_steps s.
Proof. intros s;unfold wg_steps,wc_unit_shape,wc_depth;cbn [wg_depth];rewrite Nat.mul_comm;apply Nat.div_mul;lia. Qed.

(** ** Under the premise: the A operand of every step is the machine's *)
Theorem wc_im2col_a_reads : forall device,tma_im2col_conformance device ->
  forall s N grid base rows x t half st tx image,
  wc_i2_shapeb s=true -> wc_im2colb s=true -> tg_shape_validb s=true -> wc_base_validb s base=true ->
  half<2 -> st<tg_steps s -> 128*t<N*tg_out_plane s -> (forall e,N*tg_plane s<=e -> x e=0%Z) ->
  device (wc_i2_map s N) (wc_i2_load s base grid t st) tx (wc_i2_words x) image ->
  forall m kk,m<64 -> kk<8 -> wc_slot_liveb s wc_i2_geometry rows t (64*half+m)=true ->
  image (wg_k_address (wc_a_descriptor s grid base (wc_unit_tile t half) st) m kk)=
  wc_unit_a s wc_i2_geometry rows x t half (wg_index (wc_unit_shape s) m (8*st+kk)).
Proof.
  intros device [_ Places] s N grid base rows x t half st tx image Sh I V B H St Tl Beyond Device m kk M K Live.
  pose proof (wc_i2_facts_of s Sh I) as F.
  assert (Np:0<N) by (destruct N;lia).
  rewrite (wc_i2_address s grid base t half st m kk (wc_i2_plan_of s F) B H M K).
  assert (Ri:(0<=Z.of_nat (64*(2*(t mod 2)+half)+m)<256)%Z)
    by (pose proof (Nat.mod_upper_bound t 2 ltac:(lia));lia).
  assert (Ci:(0<=Z.of_nat (8*(st mod 4)+kk)<32)%Z) by (pose proof (Nat.mod_upper_bound st 4 ltac:(lia));lia).
  rewrite (Places _ _ _ _ _ (wc_i2_map_valid s N F V Np) (wc_i2_load_valid s N grid base t st F V B St Tl) Device _ _ Ri Ci).
  exact (wc_i2_value s N grid base rows x t half st m kk F V H M K St Live Beyond).
Qed.

(** The im2col plan reads its A operands through [wc_a_descriptor]. *)
Lemma wc_i2_plan_a : forall s grid base ut st,wc_tapreuseb s=false ->
  wg_plan_a (wc_unit_plan (wc_plan s grid base) ut) 0 st=wc_a_descriptor s grid base ut st.
Proof. intros s grid base ut st T;unfold wc_plan;rewrite T;reflexivity. Qed.

(** ** The machine's image: the device's, with [+0] at the A addresses of the dead slots
    The kernel stages every row of a super tile, the rows of dead slots included (a linear tile may run into a batch
    the caller has not written at a partial activity), and folds [+0] in their place into its guard. The machine's
    A words of dead slots are [+0] ([wc_unit_a]), so the image of the machine run is the device's with [+0] at those
    addresses ([wc_i2_patched]). The rows of the unit read disjoint addresses ([wc_i2_address_rows]), so a live row
    reads the same words in both images ([wc_i2_patched_live]): its instructions' results are the device's. *)
Definition wc_i2_dead_addressb s grid base rows t half st (address:Z) : bool :=
  existsb (fun m=>negb (wc_slot_liveb s wc_i2_geometry rows t (64*half+m)) &&
    existsb (fun kk=>Z.eqb address (wg_k_address (wc_a_descriptor s grid base (wc_unit_tile t half) st) m kk)) (seq 0 8))
    (seq 0 64).
Definition wc_i2_patched s grid base rows t half (image_a:nat->Z->Z) st (address:Z) : Z :=
  if wc_i2_dead_addressb s grid base rows t half st address then 0%Z else image_a st address.

Lemma wc_i2_address_rows : forall s grid base t half st m kk m' kk',wc_i2_plan_facts s -> wc_base_validb s base=true -> half<2 ->
  m<64 -> kk<8 -> m'<64 -> kk'<8 ->
  wg_k_address (wc_a_descriptor s grid base (wc_unit_tile t half) st) m kk=
  wg_k_address (wc_a_descriptor s grid base (wc_unit_tile t half) st) m' kk' -> m=m'.
Proof.
  intros s grid base t half st m kk m' kk' F B H M K M' K' E.
  rewrite (wc_i2_address s grid base t half st m kk F B H M K),(wc_i2_address s grid base t half st m' kk' F B H M' K') in E.
  unfold i2_address in E.
  destruct (wc_base_valid_facts s base B) as [B0 _].
  destruct (wipf_stage s F) as [_ SBp].
  assert (D0:(0<=i2_dst (wc_i2_load s base grid t st))%Z)
    by (cbn [wc_i2_load i2_dst];unfold wc_stage_base;pose proof (Nat2Z.is_nonneg (wc_stage s grid t st));nia).
  apply wg_xor_swizzle_injective in E;[|lia|lia|lia].
  pose proof (Nat.mod_upper_bound st 4 ltac:(lia)).
  lia.
Qed.

Lemma wc_i2_patched_live : forall s grid base rows t half image_a st m kk,wc_i2_plan_facts s -> wc_base_validb s base=true ->
  half<2 -> m<64 -> kk<8 -> wc_slot_liveb s wc_i2_geometry rows t (64*half+m)=true ->
  let address:=wg_k_address (wc_a_descriptor s grid base (wc_unit_tile t half) st) m kk in
  wc_i2_patched s grid base rows t half image_a st address=image_a st address.
Proof.
  intros s grid base rows t half image_a st m kk F B H M K Live address.
  unfold wc_i2_patched.
  destruct (wc_i2_dead_addressb s grid base rows t half st address) eqn:Dead;[|reflexivity].
  exfalso;unfold wc_i2_dead_addressb in Dead;apply existsb_exists in Dead as (m'&Hm'&Dead).
  apply andb_true_iff in Dead as (NL&Dead);apply existsb_exists in Dead as (kk'&Hkk'&Dead).
  apply in_seq in Hm',Hkk';apply Z.eqb_eq in Dead.
  pose proof (wc_i2_address_rows s grid base t half st m kk m' kk' F B H M K ltac:(lia) ltac:(lia) Dead) as E.
  subst m';rewrite Live in NL;discriminate.
Qed.

Lemma wc_i2_patched_dead : forall s grid base rows t half image_a st m kk,m<64 -> kk<8 ->
  wc_slot_liveb s wc_i2_geometry rows t (64*half+m)=false ->
  wc_i2_patched s grid base rows t half image_a st (wg_k_address (wc_a_descriptor s grid base (wc_unit_tile t half) st) m kk)=0%Z.
Proof.
  intros s grid base rows t half image_a st m kk M K Dead.
  unfold wc_i2_patched.
  replace (wc_i2_dead_addressb _ _ _ _ _ _ _ _) with true;[reflexivity|].
  symmetry;unfold wc_i2_dead_addressb;apply existsb_exists;exists m;split;[apply in_seq;lia|].
  rewrite Dead;cbn [negb andb];apply existsb_exists;exists kk;split;[apply in_seq;lia|apply Z.eqb_refl].
Qed.

(** So, under the machine guard (whose fixed-point check makes every raw word of a live slot its own [rna]), the
    patched images of the loads are the A part of the machine's staged image ([wc_staged]) of the unit: the operand
    tile of the existing stage, so [wc_initial_run_outputs_related_at] and the stage relation apply unchanged. *)
Theorem wc_im2col_a_staged : forall device,tma_im2col_conformance device ->
  forall s N grid base rows w x t half (tx:nat->Z) (image_a:nat->Z->Z),
  wc_i2_shapeb s=true -> wc_im2colb s=true -> tg_shape_validb s=true -> wc_base_validb s base=true ->
  tc_words_valid x -> half<2 -> 128*t<N*tg_out_plane s -> (forall e,N*tg_plane s<=e -> x e=0%Z) ->
  (forall st,st<tg_steps s -> device (wc_i2_map s N) (wc_i2_load s base grid t st) (tx st) (wc_i2_words x) (image_a st)) ->
  wc_guardb s wc_i2_geometry rows w x t half=true ->
  forall st,st<wg_steps (wc_unit_shape s) -> forall m k,m<64 -> k<8 ->
    wc_i2_patched s grid base rows t half image_a st
      (wg_k_address (wg_plan_a (wc_unit_plan (wc_plan s grid base) (wc_unit_tile t half)) 0 st) m k)=
    wg_a_word (wc_unit_shape s) (wc_unit_a s wc_i2_geometry rows x t half) 0 m (8*st+k).
Proof.
  intros device Conf s N grid base rows w x t half tx image_a Sh I V B Xv H Tl Beyond Devices Guard st St m k M K.
  pose proof (wc_i2_facts_of s Sh I) as F.
  destruct (wc_i2_terms s F) as [Terms Depth].
  assert (St':st<tg_steps s) by (rewrite (wc_unit_steps_im2col s) in St;exact St).
  rewrite (wc_i2_plan_a s grid base _ st (wif_tr s F)).
  unfold wg_a_word;cbn [wg_rows wc_unit_shape].
  assert (R0:wg_tile_row (wc_unit_shape s) 0=0) by (unfold wg_tile_row;rewrite Nat.Div0.div_0_l;lia).
  rewrite R0,Nat.add_0_l,(proj2 (Nat.ltb_lt m 64) M).
  assert (KD:8*st+k<wc_depth s) by (unfold wc_depth;lia).
  destruct (wc_slot_liveb s wc_i2_geometry rows t (64*half+m)) eqn:Live.
  2:{ rewrite (wc_i2_patched_dead s grid base rows t half image_a st m k M K Live).
      destruct (wc_index_split s m (8*st+k) ltac:(lia) KD) as [Q R].
      unfold wc_unit_a;rewrite Q,R,Live;symmetry;exact wc_rna_zero. }
  rewrite (wc_i2_patched_live s grid base rows t half image_a st m k (wc_i2_plan_of s F) B H M K Live).
  rewrite (wc_im2col_a_reads device Conf s N grid base rows x t half st (tx st) (image_a st) Sh I V B H St' Tl Beyond
    (Devices st St') m k M K Live).
  unfold wc_guardb in Guard;apply andb_true_iff in Guard as [G Fx].
  unfold wg_guardb in G;apply andb_true_iff in G as [GA _].
  rewrite forallb_forall in GA;specialize (GA m ltac:(apply in_seq;lia)).
  rewrite R0,Nat.add_0_l in GA;cbn [wg_rows wc_unit_shape] in GA.
  rewrite (proj2 (Nat.ltb_lt m 64) M),forallb_forall in GA.
  specialize (GA (8*st+k) ltac:(apply in_seq;cbn [wg_depth wc_unit_shape];lia)).
  unfold wc_fixed_tileb in Fx;apply andb_true_iff in Fx as [FA _].
  rewrite forallb_forall in FA;specialize (FA m ltac:(apply in_seq;lia)).
  rewrite forallb_forall in FA;specialize (FA (8*st+k) ltac:(apply in_seq;lia)).
  symmetry;apply wpl_rna_fixed;[apply (wc_unit_a_valid s wc_i2_geometry rows x t half Xv)|exact FA|exact GA].
Qed.
(** The h100@v0 instance: the adopted im2col premise (pending device validation). *)
Theorem wc_im2col_a_staged_h100 : forall device,h100_tma_im2col_conformance device ->
  forall s N grid base rows w x t half (tx:nat->Z) (image_a:nat->Z->Z),
  wc_i2_shapeb s=true -> wc_im2colb s=true -> tg_shape_validb s=true -> wc_base_validb s base=true ->
  tc_words_valid x -> half<2 -> 128*t<N*tg_out_plane s -> (forall e,N*tg_plane s<=e -> x e=0%Z) ->
  (forall st,st<tg_steps s -> device (wc_i2_map s N) (wc_i2_load s base grid t st) (tx st) (wc_i2_words x) (image_a st)) ->
  wc_guardb s wc_i2_geometry rows w x t half=true ->
  forall st,st<wg_steps (wc_unit_shape s) -> forall m k,m<64 -> k<8 ->
    wc_i2_patched s grid base rows t half image_a st
      (wg_k_address (wg_plan_a (wc_unit_plan (wc_plan s grid base) (wc_unit_tile t half)) 0 st) m k)=
    wg_a_word (wc_unit_shape s) (wc_unit_a s wc_i2_geometry rows x t half) 0 m (8*st+k).
Proof. intros device C;exact (wc_im2col_a_staged device C). Qed.

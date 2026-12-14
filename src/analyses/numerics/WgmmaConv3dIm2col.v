(** * The volumetric im2col form of the direct TF32 [wgmma] convolution: its A operand placed by rank-5 TMA im2col
    loads (KernelBench L2 #77; study/compiler_requests/tf32-wgmma-conv3d)

    The 2D im2col form (analyses/numerics/WgmmaConvIm2col.v) with a depth tap loop. The source is the NHWC form of
    the generalized TF32 convolution template (spec/machine/Tf32ConvContraction.v) with depth: one flattened input
    channel of width [W*IC] read at the column stride [IC] ([wc_ic]), unit depth and row strides, depth [D],
    filter [(KD, KH, KW*IC)], padding [(PD, PH, PW*IC)] and dilations [(DD, DH, 1)] ([wc3_formb]). Its term [k] is
    [tap*IC + ic] with [tap = (kd*KH + kh)*KW + kw] ([wc3_coordinates]).

    The plan is the 2D im2col plan unchanged (analyses/wgmma/WgmmaConvPlan.v): its descriptors, ring and stages
    depend on the shape only through [OC], [IC] and the term count, so the same [wc_a_descriptor] reads a step of a
    volumetric shape ([wc_i2_plan_facts]). Its block tiles are linear: slot [n] of tile [t] is the output position
    [P = 128*t + n] of the flattened (batch, depth, row, column) order, batch [P / OP] and position [P mod OP] of
    the template ([OP = OD*OH*OW], [wc3_slot_batch], [wc3_slot_position]).

    The producer stages the A rows of super tile [t/2] for chunk [c] of step [st] by one rank-5 TMA im2col load
    ([wc3_load]) of the rounded NDHWC input through [wc3_map]: corners [-PW], [-PH], [-PD] and [PW - (KW-1)],
    [PH - (KH-1)*DH], [PD - (KD-1)*DD], so that the bounding box is the output extent on each axis and the box's
    pixel order is the slot order; the base pixel is the super tile's first position; the im2col offsets are the
    tap [(kw, kh*DH, kd*DD)]; the channels are the chunk's 32.

    [wc3_im2col_a_reads]: under the placement half of the h100@v0 rank-5 TMA im2col premise
    ([tma_im2col5_conformance], spec/target/TmaIm2col5.v; approved 2026-11-18, pending device validation), the word
    at every address the A descriptor of unit tile [2*t + half] and step [st] reads is [wc3_raw]: the input word
    of the template's window at the slot's position and the step's term ([tg_input_index]), or [+0] for a term
    outside the input ([tg_insideb]) or past [K]. Rounded with [tf32_rna_word] it is the template's B operand word
    [tg_b_word] ([wc3_raw_rna]). [wc3_im2col_a_unit]: with [+0] at the rows of dead slots, the image is
    [wc3_unit_a] at every A address of the unit, the volumetric generalization of the 2D machine's [wc_unit_a]
    ([wc3_unit_a_planar]: on a 2D shape, one output depth plane, the two are equal). Under the caller's input-range
    precondition every such word is in range ([wc3_unit_a_in_range]), as for the guard-free 2D machine.

    No machine in spec/machine models a volumetric output: [WgmmaConvContraction]'s slots have one depth plane. The
    machine these theorems stage (a guard-free linear [wgmma] convolution with [wc3_unit_a] as its A words) is
    proposed text pending approval (study/compiler_requests/tf32-wgmma-conv3d/README.md); nothing here assumes it.

    Hypotheses of the device side, as in 2D: the global words beyond the [N] volumes of the tensor map are [+0],
    and the tile starts below [N*OP]. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia ArithRing.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import Tf32Numerics TmaIm2col TmaIm2col5.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction WgmmaTf32Contraction WgmmaConvContraction.
From Kcert.Analyses.tf32conv Require Import Tf32ConvShape.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaConvPlan.
From Kcert.Analyses.numerics Require Import WgmmaConvNumerics WgmmaConvIm2col WgmmaConvRange.
Import ListNotations.
Open Scope nat_scope.

(** ** The volumetric NHWC form *)
Definition wc3_shapeb s :=
  Nat.eqb (tg_in_channels s) 1 && Nat.eqb (tg_stride_d s) 1 && Nat.eqb (tg_stride_h s) 1 &&
  Nat.eqb (tg_dilation_w s) 1 && Nat.ltb 0 (wc_ic s) && Nat.eqb (tg_width s mod wc_ic s) 0 &&
  Nat.eqb (tg_kernel_w s mod wc_ic s) 0 && Nat.eqb (tg_pad_w s mod wc_ic s) 0.
(** The premise's ranges on the depth axis: offset [(KD-1)*DD <= 15] and padding at most [15] (corners [-PD] and
    [PD - (KD-1)*DD] in [[-16, 15]]); [wc_im2colb] checks the width and height axes. *)
Definition wc3_rangesb s := Nat.leb ((tg_kernel_d s-1)*tg_dilation_d s) 15 && Nat.leb (tg_pad_d s) 15.
Definition wc3_formb s := wc3_shapeb s && wc_im2colb s && wc3_rangesb s.

Record wc3_facts s := {
  w3_plan:wc_i2_plan_facts s;
  w3_in:tg_in_channels s=1; w3_sd:tg_stride_d s=1; w3_sh:tg_stride_h s=1; w3_dw:tg_dilation_w s=1;
  w3_w:tg_width s=(tg_width s/wc_ic s)*wc_ic s; w3_kw:tg_kernel_w s=wc_kw s*wc_ic s;
  w3_pw:tg_pad_w s=(tg_pad_w s/wc_ic s)*wc_ic s;
  w3_ranges:wc_kw s-1<=15 /\ (wc_kh s-1)*tg_dilation_h s<=15 /\ tg_pad_w s/wc_ic s<=15 /\ tg_pad_h s<=15 /\
    (tg_kernel_d s-1)*tg_dilation_d s<=15 /\ tg_pad_d s<=15
}.
Lemma wc3_facts_of : forall s,wc3_formb s=true -> wc3_facts s.
Proof.
  intros s Form;unfold wc3_formb,wc3_shapeb,wc3_rangesb in Form;repeat rewrite andb_true_iff in Form.
  destruct Form as [[[[[[[[[In Sd] Sh] Dw] Ic] Wm] Km] Pm] I] [Rd Rp]].
  apply Nat.eqb_eq in In,Sd,Sh,Dw,Wm,Km,Pm;apply Nat.ltb_lt in Ic;apply Nat.leb_le in Rd,Rp.
  pose proof I as I';unfold wc_im2colb in I';repeat rewrite andb_true_iff in I'.
  destruct I' as [_ R];unfold wc_i2_rangesb in R;repeat rewrite andb_true_iff in R;destruct R as [[[R1 R2] R3] R4].
  apply Nat.leb_le in R1,R2,R3,R4.
  constructor;auto.
  - exact (wc_i2_plan_facts_of s Ic I).
  - pose proof (Nat.div_mod_eq (tg_width s) (wc_ic s));lia.
  - unfold wc_kw;pose proof (Nat.div_mod_eq (tg_kernel_w s) (wc_ic s));lia.
  - pose proof (Nat.div_mod_eq (tg_pad_w s) (wc_ic s));lia.
  - repeat split;lia.
Qed.

(** ** Terms: [K = KD*KH*KW*IC] in tap-major order *)
Definition wc3_taps s := tg_kernel_d s*wc_kh s*wc_kw s.
Lemma wc3_terms : forall s,wc3_facts s -> tg_terms s=wc3_taps s*wc_ic s /\ wc_depth s=tg_terms s.
Proof.
  intros s F.
  assert (T:tg_terms s=wc3_taps s*wc_ic s).
  { unfold tg_terms,tg_taps,wc3_taps,wc_kh;rewrite (w3_in s F),(w3_kw s F);lia. }
  split;[exact T|].
  pose proof (wipf_cpt s (w3_plan s F)) as Cpt.
  unfold wc_depth,tg_steps;rewrite T.
  replace (wc3_taps s*wc_ic s+7) with (7+(4*wc3_taps s*wc_cpt s)*8) by (rewrite Cpt;lia).
  rewrite Nat.div_add by lia;rewrite Nat.div_small by lia;rewrite Cpt;lia.
Qed.
Lemma wc3_steps : forall s,wc3_facts s -> tg_steps s=4*wc3_taps s*wc_cpt s.
Proof.
  intros s F;destruct (wc3_terms s F) as [T _];pose proof (wipf_cpt s (w3_plan s F)) as Cpt.
  unfold tg_steps;rewrite T.
  replace (wc3_taps s*wc_ic s+7) with (7+(4*wc3_taps s*wc_cpt s)*8) by (rewrite Cpt;lia).
  rewrite Nat.div_add by lia;rewrite Nat.div_small by lia;lia.
Qed.

(** The tap [tap = (kd*KH + kh)*KW + kw] of the chunk. *)
Definition wc3_tap_kw s tap := tap mod wc_kw s.
Definition wc3_tap_kh s tap := (tap/wc_kw s) mod wc_kh s.
Definition wc3_tap_kd s tap := tap/wc_kw s/wc_kh s.

Lemma wc3_coordinates : forall s tap ic,wc3_facts s -> tap<wc3_taps s -> ic<wc_ic s ->
  let k:=tap*wc_ic s+ic in
  tg_term_kd s k=wc3_tap_kd s tap /\ tg_term_kh s k=wc3_tap_kh s tap /\
  tg_term_kw s k=wc3_tap_kw s tap*wc_ic s+ic /\ tg_term_channel s k=0.
Proof.
  intros s tap ic F Tap Ic k.
  pose proof (wipf_ic s (w3_plan s F)) as IcP;pose proof (w3_kw s F) as Kw.
  assert (KwP:0<wc_kw s) by (unfold wc3_taps in Tap;destruct (wc_kw s);lia).
  assert (KhP:0<wc_kh s) by (unfold wc3_taps in Tap;destruct (wc_kh s);lia).
  assert (Taps:tg_taps s=wc3_taps s*wc_ic s) by (unfold tg_taps,wc3_taps,wc_kh;rewrite Kw;lia).
  assert (Klt:k<tg_taps s) by (unfold k;rewrite Taps;nia).
  assert (Km:k mod tg_taps s=k) by (apply Nat.mod_small;exact Klt).
  pose proof (Nat.div_mod_eq tap (wc_kw s));pose proof (Nat.mod_upper_bound tap (wc_kw s) ltac:(lia)).
  assert (Kd:k/(wc_kw s*wc_ic s)=tap/wc_kw s).
  { symmetry;apply (Nat.div_unique k _ _ ((tap mod wc_kw s)*wc_ic s+ic));[nia|unfold k;nia]. }
  assert (Kmd:k mod (wc_kw s*wc_ic s)=(tap mod wc_kw s)*wc_ic s+ic).
  { symmetry;apply (Nat.mod_unique k _ (tap/wc_kw s));[nia|unfold k;nia]. }
  unfold tg_term_kh,tg_term_kw,tg_term_kd,tg_term_channel,wc3_tap_kd,wc3_tap_kh,wc3_tap_kw,wc_kh;rewrite Km,Kw,Kd,Kmd.
  rewrite (Nat.div_small k (tg_taps s)) by exact Klt.
  repeat split;reflexivity.
Qed.

(** ** The output extents are the bounding box on each axis *)
Lemma wc3_axis : forall s,tg_shape_validb s=true ->
  tg_axis_validb (tg_depth s) (tg_kernel_d s) (tg_stride_d s) (tg_dilation_d s) (tg_pad_d s)=true /\
  tg_axis_validb (tg_height s) (tg_kernel_h s) (tg_stride_h s) (tg_dilation_h s) (tg_pad_h s)=true /\
  tg_axis_validb (tg_width s) (tg_kernel_w s) (tg_stride_w s) (tg_dilation_w s) (tg_pad_w s)=true.
Proof.
  intros s V;unfold tg_shape_validb in V;repeat rewrite andb_true_iff in V.
  destruct V as [[[[[[[_ _] _] _] AxD] AxH] AxW] _];auto.
Qed.
Lemma wc3_axis_facts : forall e k st d p,tg_axis_validb e k st d p=true -> 0<k /\ p<e /\ d*(k-1)+1<=e+2*p.
Proof.
  intros e k st d p A;unfold tg_axis_validb in A;repeat rewrite andb_true_iff in A.
  destruct A as [[[[[[K0 _] _] P] Fit] _] _];apply Nat.ltb_lt in K0,P;apply Nat.leb_le in Fit;lia.
Qed.

Lemma wc3_out_w : forall s,wc3_facts s -> tg_shape_validb s=true ->
  Z.of_nat (tg_out_w s)=(Z.of_nat (tg_width s/wc_ic s)+2*Z.of_nat (tg_pad_w s/wc_ic s)-Z.of_nat (wc_kw s-1))%Z /\
  wc_kw s-1<=tg_width s/wc_ic s+2*(tg_pad_w s/wc_ic s).
Proof.
  intros s F V.
  pose proof (wipf_ic s (w3_plan s F)) as Ic;pose proof (w3_w s F) as Wd;pose proof (w3_kw s F) as Kw.
  pose proof (w3_pw s F) as Pw;pose proof (w3_dw s F) as Dw.
  assert (Sw:tg_stride_w s=wc_ic s) by reflexivity.
  destruct (wc3_axis s V) as [_ [_ AxW]];destruct (wc3_axis_facts _ _ _ _ _ AxW) as [K0 [_ Fit]].
  set (W:=tg_width s/wc_ic s) in *;set (KW:=wc_kw s) in *;set (PW:=tg_pad_w s/wc_ic s) in *;set (IC:=wc_ic s) in *.
  unfold tg_out_w,tg_axis_out;rewrite Dw,Sw,Wd,Kw,Pw in *;fold IC.
  assert (KWp:0<KW) by nia.
  assert (Fit':KW<=W+2*PW) by nia.
  replace (W*IC+2*(PW*IC)-1*(KW*IC-1)-1) with ((W+2*PW-KW)*IC) by nia.
  rewrite Nat.div_mul by lia.
  split;lia.
Qed.
Lemma wc3_out_h : forall s,wc3_facts s -> tg_shape_validb s=true ->
  Z.of_nat (tg_out_h s)=(Z.of_nat (tg_height s)+2*Z.of_nat (tg_pad_h s)-Z.of_nat ((wc_kh s-1)*tg_dilation_h s))%Z /\
  (wc_kh s-1)*tg_dilation_h s<tg_height s+2*tg_pad_h s.
Proof.
  intros s F V.
  destruct (wc3_axis s V) as [_ [AxH _]];destruct (wc3_axis_facts _ _ _ _ _ AxH) as [K0 [_ Fit]].
  unfold tg_out_h,tg_axis_out,wc_kh;rewrite (w3_sh s F),Nat.div_1_r.
  rewrite (Nat.mul_comm (tg_kernel_h s-1)).
  rewrite (Nat.mul_comm (tg_dilation_h s)) in Fit.
  split;lia.
Qed.
Lemma wc3_out_d : forall s,wc3_facts s -> tg_shape_validb s=true ->
  Z.of_nat (tg_out_d s)=(Z.of_nat (tg_depth s)+2*Z.of_nat (tg_pad_d s)-Z.of_nat ((tg_kernel_d s-1)*tg_dilation_d s))%Z /\
  (tg_kernel_d s-1)*tg_dilation_d s<tg_depth s+2*tg_pad_d s.
Proof.
  intros s F V.
  destruct (wc3_axis s V) as [AxD _];destruct (wc3_axis_facts _ _ _ _ _ AxD) as [K0 [_ Fit]].
  unfold tg_out_d,tg_axis_out;rewrite (w3_sd s F),Nat.div_1_r.
  rewrite (Nat.mul_comm (tg_kernel_d s-1)).
  rewrite (Nat.mul_comm (tg_dilation_d s)) in Fit.
  split;lia.
Qed.
Lemma wc3_extents : forall s,wc3_facts s -> tg_shape_validb s=true ->
  0<tg_out_w s /\ 0<tg_out_h s /\ 0<tg_out_d s /\ tg_out_plane s=tg_out_d s*tg_out_h s*tg_out_w s /\
  0<tg_width s/wc_ic s /\ 0<tg_height s /\ 0<tg_depth s.
Proof.
  intros s F V.
  destruct (wc3_axis s V) as [AxD [AxH AxW]].
  destruct (wc3_axis_facts _ _ _ _ _ AxD) as [_ [Pd _]];destruct (wc3_axis_facts _ _ _ _ _ AxH) as [_ [Ph _]].
  destruct (wc3_axis_facts _ _ _ _ _ AxW) as [_ [Pw _]].
  pose proof (w3_w s F);pose proof (wipf_ic s (w3_plan s F)).
  unfold tg_out_w,tg_out_h,tg_out_d,tg_out_plane,tg_axis_out;repeat split;try lia.
Qed.

(** ** The printed map and loads *)
Definition wc3_map s (volumes:nat) : im2col5_map :=
  let ic:=wc_ic s in
  {|i5_channels:=Z.of_nat ic;i5_width:=Z.of_nat (tg_width s/ic);i5_height:=Z.of_nat (tg_height s);
    i5_depth:=Z.of_nat (tg_depth s);i5_volumes:=Z.of_nat volumes;
    i5_lower_w:=(-Z.of_nat (tg_pad_w s/ic))%Z;i5_lower_h:=(-Z.of_nat (tg_pad_h s))%Z;
    i5_lower_d:=(-Z.of_nat (tg_pad_d s))%Z;
    i5_upper_w:=(Z.of_nat (tg_pad_w s/ic)-Z.of_nat (wc_kw s-1))%Z;
    i5_upper_h:=(Z.of_nat (tg_pad_h s)-Z.of_nat ((wc_kh s-1)*tg_dilation_h s))%Z;
    i5_upper_d:=(Z.of_nat (tg_pad_d s)-Z.of_nat ((tg_kernel_d s-1)*tg_dilation_d s))%Z;
    i5_pixels:=256|}.
(** The load of step [st] of tile [t]: chunk [c = st/4] (tap [c / CPT], channel chunk [c mod CPT]) of the super
    tile [t/2] at its first position [p0 = 256*(t/2)]: volume [p0 / OP] and, in [q = p0 mod OP], depth [q/(OW*OH)],
    row [(q/OW) mod OH] and column [q mod OW], each less its padding. *)
Definition wc3_load s (base:Z) grid t st : im2col5_load :=
  let c:=st/wc_stage_steps s in let tap:=c/wc_cpt s in let cc:=c mod wc_cpt s in
  let p0:=256*(t/2) in let op:=tg_out_plane s in let ow:=tg_out_w s in let oh:=tg_out_h s in
  {|i5_dst:=wc_stage_base s base (wc_stage s grid t st);i5_c:=Z.of_nat (32*cc);
    i5_w:=(Z.of_nat ((p0 mod op) mod ow)-Z.of_nat (tg_pad_w s/wc_ic s))%Z;
    i5_h:=(Z.of_nat (((p0 mod op)/ow) mod oh)-Z.of_nat (tg_pad_h s))%Z;
    i5_d:=(Z.of_nat ((p0 mod op)/(ow*oh))-Z.of_nat (tg_pad_d s))%Z;
    i5_n:=Z.of_nat (p0/op);
    i5_off_w:=Z.of_nat (wc3_tap_kw s tap);i5_off_h:=Z.of_nat (wc3_tap_kh s tap*tg_dilation_h s);
    i5_off_d:=Z.of_nat (wc3_tap_kd s tap*tg_dilation_d s)|}.

(** ** The A words: the template's window at the slot's position *)
Definition wc3_raw s (x:nat->Z) b p k : Z :=
  if Nat.ltb k (tg_terms s) && tg_insideb s p k then x (tg_input_index s b p k) else 0%Z.
Definition wc3_slot_batch s t n := wc_slot_pixel t n/tg_out_plane s.
Definition wc3_slot_position s t n := wc_slot_pixel t n mod tg_out_plane s.
(** A words of half [half] of block tile [t] at [wg_index m k = m*D + k]; a dead slot (its batch at or past the
    active batches) reads [+0], as in [wc_unit_a]. *)
Definition wc3_unit_a s rows (x:nat->Z) t half (index:nat) : Z :=
  let m:=index/wc_depth s in let k:=index mod wc_depth s in
  if Nat.ltb (wc3_slot_batch s t (64*half+m)) (tg_active_batches s rows) then
    wc3_raw s x (wc3_slot_batch s t (64*half+m)) (wc3_slot_position s t (64*half+m)) k
  else 0%Z.

(** Rounded, a staged word is the template's B operand word. *)
Lemma wc3_raw_rna : forall s x b p k,tf32_rna_word (wc3_raw s x b p k)=tg_b_word s x b p k.
Proof. intros s x b p k;unfold wc3_raw,tg_b_word;destruct (_ && _);[reflexivity|exact wc_rna_zero]. Qed.

(** ** Arithmetic of the flattened order *)
Lemma wc3_mod_mod_mul : forall p a b,0<a -> 0<b -> (p mod (b*a)) mod a=p mod a.
Proof.
  intros p a b A B.
  rewrite (Nat.mul_comm b a),Nat.Div0.mod_mul_r.
  rewrite (Nat.mul_comm a ((p/a) mod b)),Nat.Div0.mod_add;apply Nat.Div0.mod_mod.
Qed.
(** The position [p = P mod OP] of the template ([tg_pos_*]) in the flattened order of [P]. *)
Lemma wc3_positions : forall P od oh ow,0<ow -> 0<oh -> 0<od ->
  let p:=P mod (od*oh*ow) in
  p mod ow=P mod ow /\ (p/ow) mod oh=(P/ow) mod oh /\ (p/ow)/oh=(P/(oh*ow)) mod od.
Proof.
  intros P od oh ow W H D p.
  assert (E:p/ow=(P/ow) mod (od*oh)) by (unfold p;rewrite <-Nat.mul_assoc,(Nat.mul_comm od (oh*ow)),
    (Nat.mul_comm oh ow),<-Nat.mul_assoc;rewrite (Nat.mul_comm ow (oh*od));
    replace (ow*(oh*od)) with ((oh*od)*ow) by lia;rewrite (wc_i2_div_mod_mul P ow (oh*od) W ltac:(lia));
    rewrite (Nat.mul_comm oh od);reflexivity).
  split;[|split].
  - unfold p;replace (od*oh*ow) with ((od*oh)*ow) by lia;apply wc3_mod_mod_mul;lia.
  - rewrite E;replace (od*oh) with (od*oh) by reflexivity;apply wc3_mod_mod_mul;lia.
  - rewrite E,(wc_i2_div_mod_mul (P/ow) oh od H D),Nat.Div0.div_div,(Nat.mul_comm ow oh);reflexivity.
Qed.

(** The super tile's first position [p0] and the row [R] of slot [P = p0 + R]. *)
Lemma wc3_base_split : forall p0 od oh ow,0<ow -> 0<oh -> 0<od ->
  let q:=p0 mod (od*oh*ow) in
  ((p0/(od*oh*ow)*od+q/(ow*oh))*oh+(q/ow) mod oh)*ow+q mod ow=p0.
Proof.
  intros p0 od oh ow W H D q.
  pose proof (Nat.div_mod_eq p0 (od*oh*ow)) as E0;fold q in E0.
  pose proof (Nat.div_mod_eq q (ow*oh)) as E1.
  assert (E2:q mod (ow*oh)=q mod ow+ow*((q/ow) mod oh)) by apply Nat.Div0.mod_mul_r.
  rewrite E2 in E1.
  set (A:=p0/(od*oh*ow)) in *;set (B:=q/(ow*oh)) in *;set (C:=(q/ow) mod oh) in *;set (Dm:=q mod ow) in *.
  clearbody A B C Dm q.
  subst p0;rewrite E1;nia.
Qed.

(** ** The box: extents, linear position and pixel coordinates *)
Lemma wc3_box_extents : forall s N,wc3_facts s -> tg_shape_validb s=true ->
  i5_box_w (wc3_map s N)=Z.of_nat (tg_out_w s) /\ i5_box_h (wc3_map s N)=Z.of_nat (tg_out_h s) /\
  i5_box_d (wc3_map s N)=Z.of_nat (tg_out_d s).
Proof.
  intros s N F V.
  destruct (wc3_out_w s F V) as [Ow _];destruct (wc3_out_h s F V) as [Oh _];destruct (wc3_out_d s F V) as [Od _].
  unfold i5_box_w,i5_box_h,i5_box_d,wc3_map;cbn [i5_width i5_height i5_depth i5_lower_w i5_lower_h i5_lower_d i5_upper_w
    i5_upper_h i5_upper_d];lia.
Qed.

Lemma wc3_linear : forall s N grid base t st R,wc3_facts s -> tg_shape_validb s=true ->
  i5_linear (wc3_map s N) (wc3_load s base grid t st) (Z.of_nat R)=Z.of_nat (256*(t/2)+R).
Proof.
  intros s N grid base t st R F V.
  destruct (wc3_box_extents s N F V) as [Bw [Bh Bd]].
  destruct (wc3_extents s F V) as [OWp [OHp [ODp [OPe _]]]].
  unfold i5_linear;rewrite Bw,Bh,Bd.
  unfold wc3_load,wc3_map;cbn [i5_n i5_d i5_h i5_w i5_lower_w i5_lower_h i5_lower_d].
  pose proof (wc3_base_split (256*(t/2)) (tg_out_d s) (tg_out_h s) (tg_out_w s) OWp OHp ODp) as Split.
  rewrite <-OPe in Split.
  set (p0:=256*(t/2)) in *;cbv zeta in Split;set (q:=p0 mod tg_out_plane s) in *.
  assert (E:Z.of_nat (p0+R)=Z.of_nat (((p0/tg_out_plane s*tg_out_d s+q/(tg_out_w s*tg_out_h s))*tg_out_h s+
    (q/tg_out_w s) mod tg_out_h s)*tg_out_w s+q mod tg_out_w s+R)) by (rewrite Split;reflexivity).
  rewrite E;repeat (rewrite Nat2Z.inj_add || rewrite Nat2Z.inj_mul).
  ring.
Qed.

Lemma wc3_pixel_coordinates : forall s N grid base t st R,wc3_facts s -> tg_shape_validb s=true ->
  let P:=256*(t/2)+R in let OP:=tg_out_plane s in
  let m5:=wc3_map s N in let l5:=wc3_load s base grid t st in
  i5_pixel_n m5 l5 (Z.of_nat R)=Z.of_nat (P/OP) /\
  i5_pixel_d m5 l5 (Z.of_nat R)=(-Z.of_nat (tg_pad_d s)+Z.of_nat (tg_pos_d s (P mod OP)))%Z /\
  i5_pixel_h m5 l5 (Z.of_nat R)=(-Z.of_nat (tg_pad_h s)+Z.of_nat (tg_pos_h s (P mod OP)))%Z /\
  i5_pixel_w m5 l5 (Z.of_nat R)=(-Z.of_nat (tg_pad_w s/wc_ic s)+Z.of_nat (tg_pos_w s (P mod OP)))%Z.
Proof.
  intros s N grid base t st R F V P OP m5 l5.
  destruct (wc3_box_extents s N F V) as [Bw [Bh Bd]].
  destruct (wc3_extents s F V) as [OWp [OHp [ODp [OPe _]]]].
  destruct (wc3_positions P (tg_out_d s) (tg_out_h s) (tg_out_w s) OWp OHp ODp) as [Pw [Ph Pd]].
  rewrite <-OPe in Pw,Ph,Pd.
  unfold m5,l5,i5_pixel_n,i5_pixel_d,i5_pixel_h,i5_pixel_w;rewrite (wc3_linear s N grid base t st R F V),Bw,Bh,Bd.
  unfold wc3_map;cbn [i5_lower_w i5_lower_h i5_lower_d].
  unfold tg_pos_d,tg_pos_h,tg_pos_w;fold P;unfold OP.
  rewrite Pw,Ph,Pd.
  rewrite <-!Nat2Z.inj_mul,<-!Nat2Z.inj_div,<-!Nat2Z.inj_mod.
  rewrite <-OPe.
  repeat split.
Qed.

(** ** The word a load places at row [R] and channel [c] of the slot's step is the template's window word *)
Lemma wc3_value : forall s N grid base x t half st m kk,
  wc3_facts s -> tg_shape_validb s=true -> half<2 -> m<64 -> kk<8 -> st<tg_steps s ->
  (forall e,N*tg_plane s<=e -> x e=0%Z) ->
  i5_value (wc3_map s N) (wc_i2_words x) (wc3_load s base grid t st)
    (Z.of_nat (64*(2*(t mod 2)+half)+m)) (Z.of_nat (8*(st mod 4)+kk))=
  wc3_raw s x (wc3_slot_batch s t (64*half+m)) (wc3_slot_position s t (64*half+m)) (8*st+kk).
Proof.
  intros s N grid base x t half st m kk F V H M K St Beyond.
  pose proof (w3_plan s F) as PF.
  destruct (wc3_terms s F) as [Terms Depth].
  destruct (wc_i2_term s st kk PF K) as [Kt Ict].
  set (tap:=st/4/wc_cpt s) in *;set (ic:=32*((st/4) mod wc_cpt s)+8*(st mod 4)+kk) in *.
  pose proof (wipf_ic s PF) as IcP.
  assert (KLt:8*st+kk<tg_terms s) by (rewrite (wc3_steps s F) in St;rewrite Terms,(wipf_cpt s PF);nia).
  assert (TapLt:tap<wc3_taps s) by (rewrite Terms in KLt;nia).
  destruct (wc3_coordinates s tap ic F TapLt Ict) as [Kd [Kh [Kw Kc]]].
  rewrite <-Kt in Kd,Kh,Kw,Kc.
  set (R:=64*(2*(t mod 2)+half)+m).
  assert (Pix:wc_slot_pixel t (64*half+m)=256*(t/2)+R) by (unfold R;rewrite <-(wc_i2_row_pixel t half m H M);reflexivity).
  unfold wc3_slot_batch,wc3_slot_position;rewrite Pix.
  destruct (wc3_pixel_coordinates s N grid base t st R F V) as [Pn [Pd [Ph Pw]]];cbv zeta in Pn,Pd,Ph,Pw.
  destruct (wc3_extents s F V) as [OWp [OHp [ODp [OPe [Wp [Hp Dp]]]]]].
  set (P:=256*(t/2)+R) in *;set (p:=P mod tg_out_plane s) in *;set (b:=P/tg_out_plane s) in *.
  unfold i5_value,i5_element;rewrite Pn,Pd,Ph,Pw.
  unfold wc3_map,wc3_load,wc_i2_words;cbn [i5_channels i5_width i5_height i5_depth i5_volumes i5_c i5_off_w i5_off_h
    i5_off_d].
  rewrite (wipf_steps s PF);fold tap.
  unfold wc3_raw,tg_insideb,tg_input_index,tg_input_at,tg_spread_d,tg_spread_h,tg_spread_w,tg_axis_inb.
  rewrite Kd,Kh,Kw,Kc,(proj2 (Nat.ltb_lt _ _) KLt).
  pose proof (w3_w s F) as Wd;pose proof (w3_pw s F) as Pwd.
  assert (Sw:tg_stride_w s=wc_ic s) by reflexivity.
  set (W:=tg_width s/wc_ic s) in *;set (PW:=tg_pad_w s/wc_ic s) in *.
  rewrite (w3_sd s F),(w3_sh s F),Sw,(w3_dw s F),(w3_in s F),Wd,Pwd,!Nat.mul_1_r.
  set (od:=tg_pos_d s p);set (oh:=tg_pos_h s p);set (ow:=tg_pos_w s p).
  set (kd:=wc3_tap_kd s tap);set (kh:=wc3_tap_kh s tap);set (kw:=wc3_tap_kw s tap).
  rewrite i2_leb_lower,i2_ltb_upper,i2_leb_lower,i2_ltb_upper,i2_leb_lower,i2_ltb_upper,i2_nat_ltb.
  rewrite (i2_width_leb PW ow kw (wc_ic s) ic IcP Ict),(i2_width_ltb PW ow kw W (wc_ic s) ic IcP Ict).
  assert (Plane:tg_plane s=tg_depth s*tg_height s*(W*wc_ic s)) by (unfold tg_plane;rewrite Wd;lia).
  rewrite Plane.
  destruct (b<?N) eqn:BN,(tg_pad_d s<=?od+kd*tg_dilation_d s) eqn:D1,(od+kd*tg_dilation_d s<?tg_pad_d s+tg_depth s) eqn:D2,
    (tg_pad_h s<=?oh+kh*tg_dilation_h s) eqn:H1,(oh+kh*tg_dilation_h s<?tg_pad_h s+tg_height s) eqn:H2,
    (PW<=?ow+kw) eqn:W1,(ow+kw<?PW+W) eqn:W2;cbn [andb];try reflexivity.
  - apply Nat.ltb_lt in BN,D2,H2,W2;apply Nat.leb_le in D1,H1,W1.
    f_equal.
    assert (Ed:(-Z.of_nat (tg_pad_d s)+Z.of_nat od+Z.of_nat (kd*tg_dilation_d s))%Z=
      Z.of_nat (od+kd*tg_dilation_d s-tg_pad_d s)) by lia.
    assert (Eh:(-Z.of_nat (tg_pad_h s)+Z.of_nat oh+Z.of_nat (kh*tg_dilation_h s))%Z=
      Z.of_nat (oh+kh*tg_dilation_h s-tg_pad_h s)) by lia.
    assert (Ew:(-Z.of_nat PW+Z.of_nat ow+Z.of_nat kw)%Z=Z.of_nat (ow+kw-PW)) by lia.
    rewrite Ed,Eh,Ew.
    assert (Ic:(Z.of_nat (32*((st/4) mod wc_cpt s))+Z.of_nat (8*(st mod 4)+kk))%Z=Z.of_nat ic) by (unfold ic;lia).
    assert (Pw':PW*wc_ic s<=(ow+kw)*wc_ic s) by (apply Nat.mul_le_mono_r;lia).
    assert (Sub:ow*wc_ic s+(kw*wc_ic s+ic)-PW*wc_ic s=(ow+kw-PW)*wc_ic s+ic).
    { rewrite Nat.mul_sub_distr_r,Nat.mul_add_distr_r in *;lia. }
    rewrite Sub,<-Z.add_assoc,Ic.
    repeat (rewrite <-Nat2Z.inj_mul || rewrite <-Nat2Z.inj_add);rewrite Nat2Z.id.
    ring.
  - apply Nat.ltb_ge in BN.
    symmetry;apply Beyond.
    rewrite Nat.add_0_r,Plane.
    assert (Nb:N*(tg_depth s*tg_height s*(W*wc_ic s))<=b*(tg_depth s*tg_height s*(W*wc_ic s))) by (apply Nat.mul_le_mono_r;lia).
    eapply Nat.le_trans;[exact Nb|];rewrite <-!Nat.add_assoc;apply Nat.le_add_r.
Qed.

(** ** The printed map and loads are in the premise's class *)
Lemma wc3_map_valid : forall s N,wc3_facts s -> tg_shape_validb s=true -> 0<N ->
  i5_map_validb (wc3_map s N)=true.
Proof.
  intros s N F V Np.
  destruct (wc3_box_extents s N F V) as [Bw [Bh Bd]].
  destruct (wc3_extents s F V) as [OWp [OHp [ODp [_ [Wp [Hp Dp]]]]]].
  pose proof (wipf_ic s (w3_plan s F)) as Ic;pose proof (wipf_ic32 s (w3_plan s F)) as Ic32.
  destruct (w3_ranges s F) as [R1 [R2 [R3 [R4 [R5 R6]]]]].
  assert (Ic32':32<=wc_ic s) by (pose proof (Nat.div_mod_eq (wc_ic s) 32);lia).
  unfold i5_map_validb,i5_cornerb;rewrite Bw,Bh,Bd.
  unfold wc3_map;cbn [i5_channels i5_width i5_height i5_depth i5_volumes i5_lower_w i5_lower_h i5_lower_d i5_upper_w
    i5_upper_h i5_upper_d i5_pixels].
  repeat rewrite andb_true_iff;repeat split;
    first [apply Z.leb_le|apply Z.ltb_lt|apply Z.eqb_eq];try lia.
  - replace 32%Z with (Z.of_nat 32) by reflexivity;rewrite <-Nat2Z.inj_mod,Ic32;reflexivity.
  - pose proof (Nat2Z.is_nonneg ((wc_kh s-1)*tg_dilation_h s));lia.
  - pose proof (Nat2Z.is_nonneg ((tg_kernel_d s-1)*tg_dilation_d s));lia.
Qed.

Lemma wc3_load_valid : forall s N grid base t st,wc3_facts s -> tg_shape_validb s=true -> wc_base_validb s base=true ->
  st<tg_steps s -> 128*t<N*tg_out_plane s -> i5_load_validb (wc3_map s N) (wc3_load s base grid t st)=true.
Proof.
  intros s N grid base t st F V B St Tl.
  pose proof (w3_plan s F) as PF.
  destruct (wc_base_valid_facts s base B) as [B0 [BA Fit]].
  destruct (wc3_box_extents s N F V) as [Bw [Bh Bd]].
  destruct (wc3_extents s F V) as [OWp [OHp [ODp [OPe _]]]].
  pose proof (wipf_ic s PF) as Ic;pose proof (wipf_cpt s PF) as Cpt.
  destruct (w3_ranges s F) as [R1 [R2 [R3 [R4 [R5 R6]]]]].
  destruct (wipf_stage s PF) as [SB SBp].
  assert (Cp:0<wc_cpt s) by lia.
  assert (TapLt:st/4/wc_cpt s<wc3_taps s).
  { rewrite (wc3_steps s F) in St;apply Nat.Div0.div_lt_upper_bound;apply Nat.Div0.div_lt_upper_bound;lia. }
  unfold wc3_taps in TapLt.
  assert (KwP:0<wc_kw s) by (destruct (wc_kw s);lia).
  assert (KhP:0<wc_kh s) by (destruct (wc_kh s);lia).
  set (tap:=st/4/wc_cpt s) in *.
  assert (KwD:wc3_tap_kw s tap<=15) by (unfold wc3_tap_kw;pose proof (Nat.mod_upper_bound tap (wc_kw s) ltac:(lia));lia).
  assert (KhD:wc3_tap_kh s tap*tg_dilation_h s<=15).
  { apply (Nat.le_trans _ ((wc_kh s-1)*tg_dilation_h s));[apply Nat.mul_le_mono_r|lia].
    unfold wc3_tap_kh;pose proof (Nat.mod_upper_bound (tap/wc_kw s) (wc_kh s) ltac:(lia));lia. }
  assert (KdD:wc3_tap_kd s tap*tg_dilation_d s<=15).
  { apply (Nat.le_trans _ ((tg_kernel_d s-1)*tg_dilation_d s));[apply Nat.mul_le_mono_r|lia].
    unfold wc3_tap_kd.
    assert (tap/wc_kw s/wc_kh s<tg_kernel_d s) by (apply Nat.Div0.div_lt_upper_bound;apply Nat.Div0.div_lt_upper_bound;nia).
    lia. }
  assert (Stage:wc_stage s grid t st<wc_stages s) by (unfold wc_stage;apply Nat.mod_upper_bound;
    unfold wc_stages;destruct (wc_im2colb s);[destruct (Nat.eqb _ 128)|destruct (Nat.eqb _ 2);[destruct (Nat.eqb _ 128)|
      destruct (wc_storesb s)]];lia).
  assert (Ring:wc_ring_bytes s=(Z.of_nat (wc_stages s)*wc_stage_bytes s)%Z)
    by (unfold wc_ring_bytes;rewrite (wipf_tr s PF);reflexivity).
  pose proof (wipf_sbytes s PF) as Ab.
  set (p0:=256*(t/2)).
  assert (P0:p0<N*tg_out_plane s) by (unfold p0;pose proof (Nat.div_mod_eq t 2);lia).
  assert (OPp:0<tg_out_plane s) by (rewrite OPe;nia).
  set (q:=p0 mod tg_out_plane s).
  assert (Q0:q<tg_out_plane s) by (apply Nat.mod_upper_bound;lia).
  assert (D0:q/(tg_out_w s*tg_out_h s)<tg_out_d s) by (apply Nat.Div0.div_lt_upper_bound;rewrite OPe in Q0;nia).
  assert (H0:(q/tg_out_w s) mod tg_out_h s<tg_out_h s) by (apply Nat.mod_upper_bound;lia).
  assert (W0:q mod tg_out_w s<tg_out_w s) by (apply Nat.mod_upper_bound;lia).
  assert (N0:p0/tg_out_plane s<N) by (apply Nat.Div0.div_lt_upper_bound;nia).
  assert (Cc:(st/wc_stage_steps s) mod wc_cpt s<wc_cpt s) by (apply Nat.mod_upper_bound;lia).
  unfold i5_load_validb,i5_offsetb,i5_tx_bytes;rewrite Bw,Bh,Bd.
  unfold wc3_map,wc3_load;cbn [i5_dst i5_c i5_w i5_h i5_d i5_n i5_off_w i5_off_h i5_off_d i5_channels i5_volumes
    i5_lower_w i5_lower_h i5_lower_d i5_pixels].
  rewrite (wipf_steps s PF) in *;fold p0 q tap.
  repeat rewrite andb_true_iff;repeat split;first [apply Z.leb_le|apply Z.ltb_lt|apply Z.eqb_eq];
    unfold wc_stage_base in *;try lia.
  - rewrite Z.add_mod,BA,Z.mul_mod,SB,Z.mul_0_r by lia;reflexivity.
  - assert (Z.of_nat (wc_stage s grid t st)+1<=Z.of_nat (wc_stages s))%Z by lia.
    rewrite Ring in Fit;nia.
  - rewrite Nat2Z.inj_mul,Z.mul_comm,Z_mod_mult;reflexivity.
Qed.

(** ** Under the premise: the A operand of every step is the template's window *)
Theorem wc3_im2col_a_reads : forall device,tma_im2col5_conformance device ->
  forall s N grid base x t half st tx image,
  wc3_formb s=true -> tg_shape_validb s=true -> wc_base_validb s base=true ->
  half<2 -> st<tg_steps s -> 128*t<N*tg_out_plane s -> (forall e,N*tg_plane s<=e -> x e=0%Z) ->
  device (wc3_map s N) (wc3_load s base grid t st) tx (wc_i2_words x) image ->
  forall m kk,m<64 -> kk<8 ->
  image (wg_k_address (wc_a_descriptor s grid base (wc_unit_tile t half) st) m kk)=
  wc3_raw s x (wc3_slot_batch s t (64*half+m)) (wc3_slot_position s t (64*half+m)) (8*st+kk).
Proof.
  intros device [_ Places] s N grid base x t half st tx image Form V B H St Tl Beyond Device m kk M K.
  pose proof (wc3_facts_of s Form) as F.
  assert (Np:0<N) by (destruct N;lia).
  rewrite (wc_i2_address s grid base t half st m kk (w3_plan s F) B H M K).
  assert (Ri:(0<=Z.of_nat (64*(2*(t mod 2)+half)+m)<256)%Z)
    by (pose proof (Nat.mod_upper_bound t 2 ltac:(lia));lia).
  assert (Ci:(0<=Z.of_nat (8*(st mod 4)+kk)<32)%Z) by (pose proof (Nat.mod_upper_bound st 4 ltac:(lia));lia).
  change (i2_address (wc_i2_load s base grid t st) (Z.of_nat (64*(2*(t mod 2)+half)+m)) (Z.of_nat (8*(st mod 4)+kk)))
    with (i5_address (wc3_load s base grid t st) (Z.of_nat (64*(2*(t mod 2)+half)+m)) (Z.of_nat (8*(st mod 4)+kk))).
  rewrite (Places _ _ _ _ _ (wc3_map_valid s N F V Np) (wc3_load_valid s N grid base t st F V B St Tl) Device _ _ Ri Ci).
  exact (wc3_value s N grid base x t half st m kk F V H M K St Beyond).
Qed.
Theorem wc3_im2col_a_reads_h100 : forall device,h100_tma_im2col5_conformance device ->
  forall s N grid base x t half st tx image,
  wc3_formb s=true -> tg_shape_validb s=true -> wc_base_validb s base=true ->
  half<2 -> st<tg_steps s -> 128*t<N*tg_out_plane s -> (forall e,N*tg_plane s<=e -> x e=0%Z) ->
  device (wc3_map s N) (wc3_load s base grid t st) tx (wc_i2_words x) image ->
  forall m kk,m<64 -> kk<8 ->
  image (wg_k_address (wc_a_descriptor s grid base (wc_unit_tile t half) st) m kk)=
  wc3_raw s x (wc3_slot_batch s t (64*half+m)) (wc3_slot_position s t (64*half+m)) (8*st+kk).
Proof. intros device C;exact (wc3_im2col_a_reads device C). Qed.

(** ** The unit's A words, with [+0] at the rows of dead slots
    The kernel stages every row of a super tile, the rows of dead slots included, as in 2D; the image of the unit is
    the device's with [+0] at those rows' addresses ([wc_i2_patched]: the liveness of a linear slot,
    [wc_slot_liveb], is its batch against the active batches, [OP] counting the depth planes). *)
Lemma wc3_live : forall s rows t n,
  wc_slot_liveb s wc_i2_geometry rows t n=Nat.ltb (wc3_slot_batch s t n) (tg_active_batches s rows).
Proof. intros s rows t n;reflexivity. Qed.

Theorem wc3_im2col_a_unit : forall device,tma_im2col5_conformance device ->
  forall s N grid base rows x t half (tx:nat->Z) (image_a:nat->Z->Z),
  wc3_formb s=true -> tg_shape_validb s=true -> wc_base_validb s base=true ->
  half<2 -> 128*t<N*tg_out_plane s -> (forall e,N*tg_plane s<=e -> x e=0%Z) ->
  (forall st,st<tg_steps s -> device (wc3_map s N) (wc3_load s base grid t st) (tx st) (wc_i2_words x) (image_a st)) ->
  forall st,st<tg_steps s -> forall m k,m<64 -> k<8 ->
    wc_i2_patched s grid base rows t half image_a st
      (wg_k_address (wg_plan_a (wc_unit_plan (wc_plan s grid base) (wc_unit_tile t half)) 0 st) m k)=
    wc3_unit_a s rows x t half (wg_index (wc_unit_shape s) m (8*st+k)).
Proof.
  intros device Conf s N grid base rows x t half tx image_a Form V B H Tl Beyond Devices st St m k M K.
  pose proof (wc3_facts_of s Form) as F.
  destruct (wc3_terms s F) as [Terms Depth].
  assert (KD:8*st+k<wc_depth s) by (unfold wc_depth;lia).
  assert (D0:0<wc_depth s) by lia.
  rewrite (wc_i2_plan_a s grid base _ st (wipf_tr s (w3_plan s F))).
  destruct (wc_index_split s m (8*st+k) D0 KD) as [Q R].
  unfold wc3_unit_a;rewrite Q,R,<-wc3_live.
  destruct (wc_slot_liveb s wc_i2_geometry rows t (64*half+m)) eqn:Live.
  - rewrite (wc_i2_patched_live s grid base rows t half image_a st m k (w3_plan s F) B H M K Live).
    exact (wc3_im2col_a_reads device Conf s N grid base x t half st (tx st) (image_a st) Form V B H St Tl Beyond
      (Devices st St) m k M K).
  - exact (wc_i2_patched_dead s grid base rows t half image_a st m k M K Live).
Qed.
Theorem wc3_im2col_a_unit_h100 : forall device,h100_tma_im2col5_conformance device ->
  forall s N grid base rows x t half (tx:nat->Z) (image_a:nat->Z->Z),
  wc3_formb s=true -> tg_shape_validb s=true -> wc_base_validb s base=true ->
  half<2 -> 128*t<N*tg_out_plane s -> (forall e,N*tg_plane s<=e -> x e=0%Z) ->
  (forall st,st<tg_steps s -> device (wc3_map s N) (wc3_load s base grid t st) (tx st) (wc_i2_words x) (image_a st)) ->
  forall st,st<tg_steps s -> forall m k,m<64 -> k<8 ->
    wc_i2_patched s grid base rows t half image_a st
      (wg_k_address (wg_plan_a (wc_unit_plan (wc_plan s grid base) (wc_unit_tile t half)) 0 st) m k)=
    wc3_unit_a s rows x t half (wg_index (wc_unit_shape s) m (8*st+k)).
Proof. intros device C;exact (wc3_im2col_a_unit device C). Qed.

(** ** Under the caller's input-range precondition every staged word is in range *)
Lemma wc3_unit_a_in_range : forall s rows x t half,wcf_words_in_range x ->
  forall i,wcf_wordb (wc3_unit_a s rows x t half i)=true.
Proof.
  intros s rows x t half X i;unfold wc3_unit_a,wc3_raw.
  destruct (Nat.ltb _ _);[|exact wcf_zero].
  destruct (_ && _);[apply X|exact wcf_zero].
Qed.

(** ** The 2D im2col form is the one-plane case
    On a shape of one output depth plane, [wc3_unit_a] is the 2D machine's [wc_unit_a] of the linear geometry: the
    volumetric A words generalize the 2D ones, and [wc3_im2col_a_unit] the 2D staging of [wc_im2col_a_staged]. *)
Lemma wc3_slot_planar : forall s t n,tg_shape_validb s=true -> tg_out_d s=1 ->
  wc_slot_activeb s wc_i2_geometry t n=true /\
  wc_slot_position s wc_i2_geometry t n=wc3_slot_position s t n.
Proof.
  intros s t n V Od.
  pose proof (tg_shape_validb_facts s V) as Shape;destruct (tg_out_positive s Shape) as [_ [Oh Ow]].
  assert (OP:tg_out_plane s=tg_out_h s*tg_out_w s) by (unfold tg_out_plane;rewrite Od;lia).
  split.
  - unfold wc_slot_activeb,wc_slot_oh,wc_slot_ow;cbn [wc_i2_geometry wc_linear].
    apply andb_true_iff;split;apply Nat.ltb_lt;[|apply Nat.mod_upper_bound;lia].
    apply Nat.Div0.div_lt_upper_bound;rewrite Nat.mul_comm,<-OP;apply Nat.mod_upper_bound;lia.
  - unfold wc_slot_position,wc_slot_oh,wc_slot_ow,wc3_slot_position;cbn [wc_i2_geometry wc_linear].
    set (P:=wc_slot_pixel t n).
    pose proof (Nat.div_mod_eq (P mod tg_out_plane s) (tg_out_w s)) as E.
    rewrite OP in E|-*.
    rewrite (wc3_mod_mod_mul P (tg_out_w s) (tg_out_h s) Ow Oh) in E.
    lia.
Qed.

Lemma wc3_unit_a_planar : forall s rows x t half,tg_shape_validb s=true -> tg_out_d s=1 ->
  forall i,wc_unit_a s wc_i2_geometry rows x t half i=wc3_unit_a s rows x t half i.
Proof.
  intros s rows x t half V Od i.
  unfold wc_unit_a,wc3_unit_a;rewrite wc3_live.
  set (m:=i/wc_depth s);set (k:=i mod wc_depth s).
  destruct (Nat.ltb _ _);[|reflexivity].
  set (n:=64*half+m).
  destruct (wc3_slot_planar s t n V Od) as [Active Pos].
  rewrite (wc_virtual_active s wc_i2_geometry t n x _ k V Active).
  rewrite Pos;reflexivity.
Qed.

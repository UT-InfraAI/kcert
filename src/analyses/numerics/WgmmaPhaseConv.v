(** * The phase route: a stride-2 transposed convolution as four direct wgmma convolutions (study/compiler_requests/h100-l2-wgmma-conv).

    A stride-2 2D transposed convolution of an [IC]-channel [H x W] input [x] (NCHW) and an [[IC, OC, KH, KW]] weight
    [w] with paddings [PH, PW],

      [y[b, oc, oh, ow] = sum over ic, th, tw with 2 ih - PH + th = oh and 2 iw - PW + tw = ow of x[b, ic, ih, iw] w[ic, oc, th, tw]]

    ([wpc_exact]; output padding only extends the output range), splits per axis into the two output phases
    [o = 2u + a]. Phase [a] of an axis of kernel [K] and padding [p] reads the [T = wpc_taps K a p] taps of residue
    [r = (a + p) mod 2] and is the stride-1 direct convolution of kernel [T] with symmetric padding [T - 1] over the
    original input: its output [u + off] ([off = wpc_offset a p]) reads input [u + off + j - (T - 1)] with the
    flipped tap [wpc_tap K a p j = r + 2 (T - 1 - j)].

    The pipeline (bench/problems/kernelbench_l2_common/wgmma_phase.py) runs each phase as the unchanged direct wgmma
    conv stage over the NHWC form ([wpc_shape]: one input channel of width [W*IC], kernel [TH x TW*IC], column stride
    [IC], padding [(TH-1, (TW-1)*IC)]), reading the exact NHWC transpose of the rounded input and the exact phase
    KRSC gather of the rounded weight. The mixed pipeline check (Tf32PipelineStage
    [source_mixed_pipeline_bound_check_sound_documented]) gives every word a phase stage publishes the stage relation
    [tc_output_related (tg_output_budget_at params s w' x' b oc p) (tg_source_chain s w' x' b oc p)] of
    [wc_mixed_stage_sound], over the words [w'] and [x'] its views read, which the exact stages wrote.

    This file composes those relations into the transposed convolution's:
    - [wpc_published_exact_at] (Tf32ConvExactAt.v): [tg_published_exact] at a profile's allowances (the wgmma
      envelope has 20; the A100 statement is the instance at 10 and is unchanged);
    - [wpc_axis_sum]: per axis, the transposed sum over the [K] taps is the phase sum over its [T] flipped taps;
    - [wpc_exact_phase]: the exact sum and the magnitude of the phase stage's output [u + off] over the NHWC and
      phase KRSC words are those of the transposed convolution at [2u + a] over the caller's words;
    - [wpc_published_transposed]: every published phase word is within
      [wpc_exact_factor allowances (TH*TW*IC) * magnitude + 2^-60] of the transposed convolution's exact sum;
      [wpc_published_transposed_wgmma] at [wgmma_tf32_documented_parameters];
    - [wpc_output_transposed]: every output [(oh, ow)] of the transposed convolution is the word phase
      [(oh mod 2, ow mod 2)] publishes at its output [(oh/2 + off_h, ow/2 + off_w)], within that envelope, when the
      phases cover the axes ([wpc_coversb]; [wpc_covers_l2] for the six L2 geometries).
    No hardware premise is added: the device premise enters through the stage relation. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Bool.Bool Arith.PeanoNat Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingUnits FloatingExpInput FloatingApproxRounding
 PolicySums PolicyOperations PolicyChains.
From Kcert.Analyses.tf32mma Require Import Tf32MmaTerms Tf32MmaChain Tf32MmaOperands Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvShape Tf32ConvOutput Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32SourceChain Tf32MmaNumerics Tf32ConvNumerics SplitTf32Policy Tf32ConvExact Tf32ConvExactAt.
Import ListNotations.
Open Scope R_scope.

(** ** One axis of the transposed convolution
    [s = o + p] is the padded output coordinate. A tap [t] contributes to output [o] when [t <= s], [s - t] is even
    and the input coordinate [(s - t)/2] is inside. *)
Open Scope nat_scope.
Definition wpc_hit n s t := (t<=?s) && Nat.even (s-t) && ((s-t)/2<?n).
Definition wpc_residue a p := (a+p) mod 2.
Definition wpc_offset a p := (a+p)/2.
Definition wpc_taps k a p := (k-wpc_residue a p+1)/2.
Definition wpc_tap k a p j := wpc_residue a p+2*(wpc_taps k a p-1-j).
(** The phase's inside condition at output [q = u + off] and tap [j]: input [q + j - (T-1)] inside [[0, n)]. *)
Definition wpc_inside n tt q j := (tt-1<=?q+j) && (q+j<?tt-1+n).

Lemma wpc_padded : forall a p u,a+p+2*u=2*(u+wpc_offset a p)+wpc_residue a p.
Proof. intros a p u;unfold wpc_offset,wpc_residue;pose proof (Nat.div_mod_eq (a+p) 2);lia. Qed.
Lemma wpc_residue_lt : forall a p,wpc_residue a p<2.
Proof. intros;unfold wpc_residue;apply Nat.mod_upper_bound;lia. Qed.

Lemma wpc_even_double : forall m,Nat.even (2*m)=true.
Proof. intros m;apply Nat.even_spec;exists m;lia. Qed.
Lemma wpc_odd_parity : forall d,Nat.even d=true -> d mod 2=0.
Proof. intros d E;apply Nat.even_spec in E as [m ->];rewrite Nat.mul_comm,Nat.Div0.mod_mul;reflexivity. Qed.

(** A tap of the other residue never contributes. *)
Lemma wpc_hit_parity : forall n q r t,r<2 -> t mod 2<>r -> wpc_hit n (2*q+r) t=false.
Proof.
 intros n q r t R P;unfold wpc_hit.
 destruct (Nat.leb_spec t (2*q+r)) as [L|L];[|reflexivity].
 destruct (Nat.even (2*q+r-t)) eqn:E;[|reflexivity].
 apply wpc_odd_parity in E;exfalso.
 pose proof (Nat.div_mod_eq t 2);pose proof (Nat.mod_upper_bound t 2 ltac:(lia)).
 pose proof (Nat.div_mod_eq (2*q+r-t) 2).
 assert (t=2*(t/2)+t mod 2) by lia.
 assert (2*q+r-t=2*((2*q+r-t)/2)) by lia.
 lia.
Qed.
(** The flipped tap [r + 2 (T-1-j)] contributes exactly when the phase input [q + j - (T-1)] is inside. *)
Lemma wpc_hit_tap : forall n q r tt j,j<tt -> wpc_hit n (2*q+r) (r+2*(tt-1-j))=wpc_inside n tt q j.
Proof.
 intros n q r tt j J;unfold wpc_hit,wpc_inside.
 destruct (Nat.leb_spec (tt-1) (q+j)) as [L|L].
 - assert (D:2*q+r-(r+2*(tt-1-j))=(q+j-(tt-1))*2) by lia.
   rewrite D,Nat.div_mul by lia.
   replace (Nat.even ((q+j-(tt-1))*2)) with true by (symmetry;apply Nat.even_spec;exists (q+j-(tt-1));lia).
   destruct (Nat.leb_spec (r+2*(tt-1-j)) (2*q+r));[|lia].
   cbn [andb];destruct (Nat.ltb_spec (q+j-(tt-1)) n),(Nat.ltb_spec (q+j) (tt-1+n));reflexivity||lia.
 - destruct (Nat.leb_spec (r+2*(tt-1-j)) (2*q+r));[lia|reflexivity].
Qed.
(** The input coordinate of the flipped tap. *)
Lemma wpc_tap_input : forall q r tt j,j<tt -> tt-1<=q+j -> (2*q+r-(r+2*(tt-1-j)))/2=q+j-(tt-1).
Proof.
 intros q r tt j J L;replace (2*q+r-(r+2*(tt-1-j))) with ((q+j-(tt-1))*2) by lia.
 apply Nat.div_mul;lia.
Qed.

Ltac wpc_div2 a := pose proof (Nat.div_mod_eq a 2);pose proof (Nat.mod_upper_bound a 2 ltac:(lia)).
Open Scope R_scope.
(** The terms of one residue, reindexed by [m]: [t = r + 2m]. *)
Lemma wpc_residue_sum : forall r (g:nat->R),(r<2)%nat -> forall k,
 policy_sum k (fun t=>if Nat.eqb (t mod 2) r then g t else 0)=policy_sum ((k-r+1)/2) (fun m=>g (r+2*m)%nat).
Proof.
 intros r g R k;induction k as [|k IH].
 - replace ((0-r+1)/2)%nat with 0%nat by (wpc_div2 (0-r+1)%nat;lia);reflexivity.
 - cbn [policy_sum];rewrite IH.
   wpc_div2 k;wpc_div2 (S k-r+1)%nat;wpc_div2 (k-r+1)%nat.
   destruct (Nat.eqb_spec (k mod 2) r) as [E|E].
   + assert (Up:((S k-r+1)/2=S ((k-r+1)/2))%nat) by lia.
     rewrite Up;cbn [policy_sum].
     replace (r+2*((k-r+1)/2))%nat with k by lia;reflexivity.
   + assert (Same:((S k-r+1)/2=(k-r+1)/2)%nat) by lia.
     rewrite Same;ring.
Qed.
(** A finite sum read backwards. *)
Lemma wpc_sum_reverse : forall n (f:nat->R),policy_sum n f=policy_sum n (fun j=>f (n-1-j)%nat).
Proof.
 induction n as [|n IH];intros f;[reflexivity|].
 rewrite policy_sum_shift,(IH (fun j=>f (S j))).
 cbn [policy_sum].
 replace (S n-1-n)%nat with 0%nat by lia.
 rewrite Rplus_comm;f_equal.
 apply policy_sum_ext;intros j J;f_equal;lia.
Qed.

(** The axis identity: the [K] taps of the transposed output [2u + a] are the [T] flipped taps of phase [a] at
    output [u + off], each present exactly when the phase input is inside. *)
Theorem wpc_axis_sum : forall n k a p u (f:nat->R),
 policy_sum k (fun t=>if wpc_hit n (2*u+a+p) t then f t else 0)=
 policy_sum (wpc_taps k a p) (fun j=>if wpc_inside n (wpc_taps k a p) (u+wpc_offset a p) j then f (wpc_tap k a p j) else 0).
Proof.
 intros n k a p u f.
 set (r:=wpc_residue a p);set (q:=(u+wpc_offset a p)%nat);set (tt:=wpc_taps k a p).
 assert (R:(r<2)%nat) by apply wpc_residue_lt.
 assert (Sd:(2*u+a+p=2*q+r)%nat) by (unfold q,r;pose proof (wpc_padded a p u);lia).
 rewrite Sd.
 transitivity (policy_sum k (fun t=>if Nat.eqb (t mod 2) r then (if wpc_hit n (2*q+r) t then f t else 0) else 0)).
 { apply policy_sum_ext;intros t _;destruct (Nat.eqb_spec (t mod 2) r) as [_|E];[reflexivity|].
   rewrite wpc_hit_parity by assumption;reflexivity. }
 rewrite (wpc_residue_sum r _ R k);fold tt.
 rewrite wpc_sum_reverse.
 apply policy_sum_ext;intros j J.
 unfold wpc_tap;fold r tt;rewrite wpc_hit_tap by exact J;reflexivity.
Qed.

(** ** The phase stage over the NHWC and phase KRSC words *)
Open Scope nat_scope.
(** The NHWC form of the phase convolution: [nhwc.flattened] of the [TH x TW] convolution with padding
    [(TH-1, TW-1)] (bench/problems/kernelbench_l2_common/wgmma_phase.phase_conv). *)
Definition wpc_shape ic oc h w th tw : tg_shape :=
 {|tg_out_channels:=oc;tg_in_channels:=1;tg_depth:=1;tg_height:=h;tg_width:=w*ic;
   tg_kernel_d:=1;tg_kernel_h:=th;tg_kernel_w:=tw*ic;tg_stride_d:=1;tg_stride_h:=1;tg_stride_w:=ic;
   tg_dilation_d:=1;tg_dilation_h:=1;tg_dilation_w:=1;tg_pad_d:=0;tg_pad_h:=th-1;tg_pad_w:=(tw-1)*ic;
   tg_bias:=false;tg_weight_flipped:=false|}.

(** The transposed convolution of the caller's words over a term function [F] of the weight and input words:
    input [x] NCHW [[N, IC, H, W]], weight [wt] [[IC, OC, KH, KW]], output [(oh, ow)] of image [b], channel [o]. *)
Definition wpc_sum ic oc h w kh kw ph pw (F:Z->Z->R) (wt x:nat->Z) b o oh ow : R :=
 policy_sum ic (fun c=>policy_sum kh (fun th=>policy_sum kw (fun tw=>
   if wpc_hit h (oh+ph) th && wpc_hit w (ow+pw) tw then
     F (wt (((c*oc+o)*kh+th)*kw+tw)) (x (((b*ic+c)*h+(oh+ph-th)/2)*w+(ow+pw-tw)/2))
   else 0%R))).
Definition wpc_exact ic oc h w kh kw ph pw :=
 wpc_sum ic oc h w kh kw ph pw (fun a c=>(fp32_word_real a*fp32_word_real c)%R).
Definition wpc_magnitude ic oc h w kh kw ph pw :=
 wpc_sum ic oc h w kh kw ph pw (fun a c=>(Rabs (fp32_word_real a)*Rabs (fp32_word_real c))%R).

Lemma wpc_divmod : forall a m r,r<m -> (a*m+r)/m=a /\ (a*m+r) mod m=r.
Proof.
 intros a m r R;split.
 - rewrite Nat.div_add_l by lia;rewrite Nat.div_small by exact R;lia.
 - rewrite Nat.add_comm,Nat.Div0.mod_add;apply Nat.mod_small;exact R.
Qed.
Lemma wpc_scaled_leb : forall a b c m,c<m -> (a*m<=?b*m+c)=(a<=?b).
Proof.
 intros a b c m C;destruct (Nat.leb_spec (a*m) (b*m+c)),(Nat.leb_spec a b);try reflexivity;exfalso;nia.
Qed.
Lemma wpc_scaled_ltb : forall a b c m,c<m -> (b*m+c<?a*m)=(b<?a).
Proof.
 intros a b c m C;destruct (Nat.ltb_spec (b*m+c) (a*m)),(Nat.ltb_spec b a);try reflexivity;exfalso;nia.
Qed.
Lemma wpc_sum_if : forall n (c:bool) (f:nat->R),policy_sum n (fun i=>if c then f i else 0%R)=if c then policy_sum n f else 0%R.
Proof. intros n c f;destruct c;[reflexivity|rewrite policy_sum_const;ring]. Qed.
Lemma wpc_sum_zero : forall n,policy_sum n (fun _=>0%R)=0%R.
Proof. intros n;rewrite policy_sum_const;ring. Qed.

(** The shape facts of the NHWC phase form. *)
Lemma wpc_shape_terms : forall ic oc h w th tw,tg_terms (wpc_shape ic oc h w th tw)=th*(tw*ic).
Proof. intros;unfold tg_terms,tg_taps,wpc_shape;cbn [tg_in_channels tg_kernel_d tg_kernel_h tg_kernel_w];lia. Qed.
Lemma wpc_shape_taps : forall ic oc h w th tw,tg_taps (wpc_shape ic oc h w th tw)=th*(tw*ic).
Proof. intros;unfold tg_taps,wpc_shape;cbn [tg_kernel_d tg_kernel_h tg_kernel_w];lia. Qed.
Lemma wpc_shape_out_w : forall ic oc h w th tw,0<ic -> 0<tw -> 0<w -> tg_out_w (wpc_shape ic oc h w th tw)=w+tw-1.
Proof.
 intros IC OC H W TH TW Ic Tw Wp.
 unfold tg_out_w,tg_axis_out,wpc_shape;cbn [tg_width tg_kernel_w tg_stride_w tg_dilation_w tg_pad_w].
 assert (E1:(TW-1)*IC=TW*IC-IC) by (rewrite Nat.mul_sub_distr_r;lia).
 assert (E2:(W+TW-2)*IC=W*IC+TW*IC-2*IC) by (rewrite Nat.mul_sub_distr_r,Nat.mul_add_distr_r;lia).
 assert (TW*IC>=IC) by nia;assert (W*IC>=IC) by nia.
 replace (W*IC+2*((TW-1)*IC)-1*(TW*IC-1)-1) with ((W+TW-2)*IC) by lia.
 rewrite Nat.div_mul by lia;lia.
Qed.
Lemma wpc_shape_out_h : forall ic oc h w th tw,0<h -> 0<th -> tg_out_h (wpc_shape ic oc h w th tw)=h+th-1.
Proof.
 intros IC OC H W TH TW Hp Th.
 unfold tg_out_h,tg_axis_out,wpc_shape;cbn [tg_height tg_kernel_h tg_stride_h tg_dilation_h tg_pad_h].
 rewrite Nat.div_1_r;lia.
Qed.

(** One term of the phase stage: term [k = jh*(TW*IC) + (jw*IC + c)] at output [P]. *)
Lemma wpc_term : forall IC OC H W KH KW (th0 tw0:nat->nat) TH TW QH QW (wt x wk xn:nat->Z) b oc,
 0<IC -> 0<H -> 0<W -> 0<TH -> 0<TW -> QH<H+TH-1 -> QW<W+TW-1 ->
 (forall ih iw c,ih<H -> iw<W -> c<IC -> xn (((b*H+ih)*W+iw)*IC+c)=x (((b*IC+c)*H+ih)*W+iw)) ->
 (forall jh jw c,jh<TH -> jw<TW -> c<IC -> wk (((oc*TH+jh)*TW+jw)*IC+c)=wt (((c*OC+oc)*KH+th0 jh)*KW+tw0 jw)) ->
 forall (F:Z->Z->R) jh jw c,jh<TH -> jw<TW -> c<IC ->
 (if tg_insideb (wpc_shape IC OC H W TH TW) (QH*(W+TW-1)+QW) (jh*(TW*IC)+(jw*IC+c)) then
    F (wk (tg_weight_index (wpc_shape IC OC H W TH TW) oc (jh*(TW*IC)+(jw*IC+c))))
      (xn (tg_input_index (wpc_shape IC OC H W TH TW) b (QH*(W+TW-1)+QW) (jh*(TW*IC)+(jw*IC+c))))
  else 0%R)=
 if wpc_inside H TH QH jh && wpc_inside W TW QW jw then
   F (wt (((c*OC+oc)*KH+th0 jh)*KW+tw0 jw)) (x (((b*IC+c)*H+(QH+jh-(TH-1)))*W+(QW+jw-(TW-1))))
 else 0%R.
Proof.
 intros IC OC H W KH KW th0 tw0 TH TW QH QW wt x wk xn b oc Ic Hp Wp Th Tw Qh Qw Nhwc Krsc F jh jw c J1 J2 C.
 set (S:=wpc_shape IC OC H W TH TW);set (P:=QH*(W+TW-1)+QW).
 assert (STaps:tg_taps S=TH*(TW*IC)) by apply wpc_shape_taps.
 assert (STerms:tg_terms S=TH*(TW*IC)) by apply wpc_shape_terms.
 assert (SOw:tg_out_w S=W+TW-1) by (apply wpc_shape_out_w;assumption).
 assert (SOh:tg_out_h S=H+TH-1) by (apply wpc_shape_out_h;assumption).
 set (k:=jh*(TW*IC)+(jw*IC+c)).
 assert (Inner:jw*IC+c<TW*IC) by nia.
 assert (Kt:k<TH*(TW*IC)) by (unfold k;nia).
 destruct (wpc_divmod jh (TW*IC) (jw*IC+c) Inner) as [Kdiv Kmod];fold k in Kdiv,Kmod.
 assert (Ch:tg_term_channel S k=0) by (unfold tg_term_channel;rewrite STaps;apply Nat.div_small;exact Kt).
 assert (Kw:tg_term_kw S k=jw*IC+c).
 { unfold tg_term_kw;rewrite STaps,(Nat.mod_small k) by exact Kt.
   unfold S,wpc_shape;cbn [tg_kernel_w];exact Kmod. }
 assert (Kh:tg_term_kh S k=jh).
 { unfold tg_term_kh;rewrite STaps,(Nat.mod_small k) by exact Kt.
   unfold S,wpc_shape;cbn [tg_kernel_w tg_kernel_h];rewrite Kdiv;apply Nat.mod_small;exact J1. }
 assert (Kd:tg_term_kd S k=0).
 { unfold tg_term_kd;rewrite STaps,(Nat.mod_small k) by exact Kt.
   unfold S,wpc_shape;cbn [tg_kernel_w tg_kernel_h];rewrite Kdiv;apply Nat.div_small;exact J1. }
 destruct (wpc_divmod QH (W+TW-1) QW Qw) as [Pdiv Pmod];fold P in Pdiv,Pmod.
 assert (Pw:tg_pos_w S P=QW) by (unfold tg_pos_w;rewrite SOw;exact Pmod).
 assert (Ph:tg_pos_h S P=QH) by (unfold tg_pos_h;rewrite SOw,SOh,Pdiv;apply Nat.mod_small;exact Qh).
 assert (Pd:tg_pos_d S P=0) by (unfold tg_pos_d;rewrite SOw,SOh,Pdiv;apply Nat.div_small;exact Qh).
 assert (Sd:tg_spread_d S P k=0) by (unfold tg_spread_d;rewrite Pd,Kd;reflexivity).
 assert (Sh:tg_spread_h S P k=QH+jh) by (unfold tg_spread_h;rewrite Ph,Kh;unfold S,wpc_shape;cbn [tg_stride_h tg_dilation_h];lia).
 assert (Sw:tg_spread_w S P k=(QW+jw)*IC+c) by (unfold tg_spread_w;rewrite Pw,Kw;unfold S,wpc_shape;cbn [tg_stride_w tg_dilation_w];lia).
 assert (Inside:tg_insideb S P k=wpc_inside H TH QH jh && wpc_inside W TW QW jw).
 { unfold tg_insideb,tg_axis_inb;rewrite Sd,Sh,Sw.
   unfold S,wpc_shape;cbn [tg_pad_d tg_depth tg_pad_h tg_height tg_pad_w tg_width].
   rewrite (wpc_scaled_leb (TW-1) (QW+jw) c IC C).
   replace ((TW-1)*IC+W*IC) with ((TW-1+W)*IC) by lia.
   rewrite (wpc_scaled_ltb (TW-1+W) (QW+jw) c IC C).
   change (0<=?0) with true;change (0<?0+1) with true;cbn [andb].
   reflexivity. }
 rewrite Inside.
 destruct (wpc_inside H TH QH jh) eqn:InH;[|reflexivity].
 destruct (wpc_inside W TW QW jw) eqn:InW;[|reflexivity].
 unfold wpc_inside in InH,InW;apply andb_true_iff in InH as [H1 H2];apply andb_true_iff in InW as [W1 W2].
 apply Nat.leb_le in H1;apply Nat.ltb_lt in H2;apply Nat.leb_le in W1;apply Nat.ltb_lt in W2.
 cbn [andb];f_equal.
 - unfold tg_weight_index;change (tg_weight_flipped S) with false;cbv iota;rewrite STerms.
   rewrite <-Krsc by assumption;f_equal;unfold k;ring.
 - unfold tg_input_index;rewrite Ch,Sd,Sh,Sw;unfold tg_input_at,tg_plane;unfold S,wpc_shape;
   cbn [tg_in_channels tg_depth tg_height tg_width tg_pad_d tg_pad_h tg_pad_w].
   rewrite <-Nhwc by lia;f_equal.
   assert (M:(TW-1)*IC<=(QW+jw)*IC) by (apply Nat.mul_le_mono_r;lia).
   replace ((QW+jw)*IC+c-(TW-1)*IC) with ((QW+jw-(TW-1))*IC+c) by (rewrite Nat.mul_sub_distr_r;lia).
   set (ih:=QH+jh-(TH-1));set (iw:=QW+jw-(TW-1)).
   change (0-0) with 0;ring.
Qed.

(** The exact-sum shape of the phase stage's output [(QH*(W+TW-1)+QW)] is the transposed convolution's at
    [(2 uh + ah, 2 uw + aw)], for any term function [F]. *)
Theorem wpc_terms : forall IC OC H W KH KW PH PW ah aw (wt x wk xn:nat->Z) b oc uh uw,
 let TH:=wpc_taps KH ah PH in let TW:=wpc_taps KW aw PW in
 let QH:=uh+wpc_offset ah PH in let QW:=uw+wpc_offset aw PW in
 0<IC -> 0<H -> 0<W -> 0<TH -> 0<TW -> QH<H+TH-1 -> QW<W+TW-1 ->
 (forall ih iw c,ih<H -> iw<W -> c<IC -> xn (((b*H+ih)*W+iw)*IC+c)=x (((b*IC+c)*H+ih)*W+iw)) ->
 (forall jh jw c,jh<TH -> jw<TW -> c<IC ->
   wk (((oc*TH+jh)*TW+jw)*IC+c)=wt (((c*OC+oc)*KH+wpc_tap KH ah PH jh)*KW+wpc_tap KW aw PW jw)) ->
 forall F:Z->Z->R,
 policy_sum (tg_terms (wpc_shape IC OC H W TH TW)) (fun k=>if tg_insideb (wpc_shape IC OC H W TH TW) (QH*(W+TW-1)+QW) k then F (wk (tg_weight_index (wpc_shape IC OC H W TH TW) oc k)) (xn (tg_input_index (wpc_shape IC OC H W TH TW) b (QH*(W+TW-1)+QW) k)) else 0%R)=
 wpc_sum IC OC H W KH KW PH PW F wt x b oc (2*uh+ah) (2*uw+aw).
Proof.
 intros IC OC H W KH KW PH PW ah aw wt x wk xn b oc uh uw TH TW QH QW Ic Hp Wp Th Tw Qh Qw Nhwc Krsc F.
 pose proof (wpc_term IC OC H W KH KW (wpc_tap KH ah PH) (wpc_tap KW aw PW) TH TW QH QW wt x wk xn b oc
   Ic Hp Wp Th Tw Qh Qw Nhwc Krsc) as Term.
 set (G:=fun th tw=>policy_sum IC (fun c=>F (wt (((c*OC+oc)*KH+th)*KW+tw))
   (x (((b*IC+c)*H+(2*uh+ah+PH-th)/2)*W+(2*uw+aw+PW-tw)/2)))).
 (* the transposed side: the channel sum innermost, then the two axis identities *)
 transitivity (policy_sum KH (fun th=>if wpc_hit H (2*uh+ah+PH) th then policy_sum KW (fun tw=>
   if wpc_hit W (2*uw+aw+PW) tw then G th tw else 0%R) else 0%R)).
 2:{ unfold wpc_sum;rewrite policy_sum_swap;apply policy_sum_ext;intros th _.
     destruct (wpc_hit H (2*uh+ah+PH) th);cbn [andb].
     - rewrite policy_sum_swap;apply policy_sum_ext;intros tw _.
       destruct (wpc_hit W (2*uw+aw+PW) tw);[reflexivity|symmetry;apply wpc_sum_zero].
     - symmetry;rewrite (policy_sum_ext IC _ (fun _=>0%R)) by (intros;apply wpc_sum_zero);apply wpc_sum_zero. }
 etransitivity;[|symmetry;apply (wpc_axis_sum H KH ah PH uh (fun th=>policy_sum KW (fun tw=>
   if wpc_hit W (2*uw+aw+PW) tw then G th tw else 0%R)))].
 cbv beta;fold TH QH.
 rewrite wpc_shape_terms,policy_sum_split.
 apply policy_sum_ext;intros jh J1.
 rewrite policy_sum_split.
 destruct (wpc_inside H TH QH jh) eqn:InH.
 2:{ rewrite (policy_sum_ext TW _ (fun _=>0%R));[apply wpc_sum_zero|].
     intros jw J2;rewrite (policy_sum_ext IC _ (fun _=>0%R));[apply wpc_sum_zero|].
     intros c C;rewrite (Term F jh jw c J1 J2 C),InH;reflexivity. }
 etransitivity;[|symmetry;apply (wpc_axis_sum W KW aw PW uw (fun tw=>G (wpc_tap KH ah PH jh) tw))].
 cbv beta;fold TW QW.
 apply policy_sum_ext;intros jw J2.
 destruct (wpc_inside W TW QW jw) eqn:InW.
 2:{ rewrite (policy_sum_ext IC _ (fun _=>0%R));[apply wpc_sum_zero|].
     intros c C;rewrite (Term F jh jw c J1 J2 C),InH,InW;reflexivity. }
 unfold G;cbv beta;apply policy_sum_ext;intros c C.
 rewrite (Term F jh jw c J1 J2 C),InH,InW;cbn [andb].
 unfold wpc_inside in InH,InW;apply andb_true_iff in InH as [H1 _];apply andb_true_iff in InW as [W1 _].
 apply Nat.leb_le in H1;apply Nat.leb_le in W1.
 assert (Eh:2*uh+ah+PH=2*QH+wpc_residue ah PH) by (unfold QH;pose proof (wpc_padded ah PH uh);lia).
 assert (Ew:2*uw+aw+PW=2*QW+wpc_residue aw PW) by (unfold QW;pose proof (wpc_padded aw PW uw);lia).
 rewrite Eh,Ew;unfold wpc_tap;fold TH TW.
 rewrite !wpc_tap_input by assumption;reflexivity.
Qed.

Theorem wpc_exact_phase : forall IC OC H W KH KW PH PW ah aw (wt x wk xn:nat->Z) b oc uh uw,
 let TH:=wpc_taps KH ah PH in let TW:=wpc_taps KW aw PW in
 let QH:=uh+wpc_offset ah PH in let QW:=uw+wpc_offset aw PW in
 0<IC -> 0<H -> 0<W -> 0<TH -> 0<TW -> QH<H+TH-1 -> QW<W+TW-1 ->
 (forall ih iw c,ih<H -> iw<W -> c<IC -> xn (((b*H+ih)*W+iw)*IC+c)=x (((b*IC+c)*H+ih)*W+iw)) ->
 (forall jh jw c,jh<TH -> jw<TW -> c<IC ->
   wk (((oc*TH+jh)*TW+jw)*IC+c)=wt (((c*OC+oc)*KH+wpc_tap KH ah PH jh)*KW+wpc_tap KW aw PW jw)) ->
 tg_exact (wpc_shape IC OC H W TH TW) wk xn b oc (QH*(W+TW-1)+QW)=wpc_exact IC OC H W KH KW PH PW wt x b oc (2*uh+ah) (2*uw+aw) /\
 tg_magnitude (wpc_shape IC OC H W TH TW) wk xn b oc (QH*(W+TW-1)+QW)=wpc_magnitude IC OC H W KH KW PH PW wt x b oc (2*uh+ah) (2*uw+aw).
Proof.
 intros IC OC H W KH KW PH PW ah aw wt x wk xn b oc uh uw TH TW QH QW Ic Hp Wp Th Tw Qh Qw Nhwc Krsc.
 split;[unfold tg_exact,wpc_exact|unfold tg_magnitude,wpc_magnitude];
  rewrite <-(wpc_terms IC OC H W KH KW PH PW ah aw wt x wk xn b oc uh uw Ic Hp Wp Th Tw Qh Qw Nhwc Krsc);reflexivity.
Qed.

(** Every published word of the phase stage at output [(QH*(W+TW-1)+QW)] is within the closed-form envelope of the transposed
    convolution's exact sum at [(2 uh + ah, 2 uw + aw)]. *)
Theorem wpc_published_transposed : forall IC OC H W KH KW PH PW ah aw (wt x wk xn:nat->Z) b oc uh uw,
 let TH:=wpc_taps KH ah PH in let TW:=wpc_taps KW aw PW in
 let QH:=uh+wpc_offset ah PH in let QW:=uw+wpc_offset aw PW in
 0<IC -> 0<H -> 0<W -> 0<TH -> 0<TW -> QH<H+TH-1 -> QW<W+TW-1 ->
 (forall ih iw c,ih<H -> iw<W -> c<IC -> xn (((b*H+ih)*W+iw)*IC+c)=x (((b*IC+c)*H+ih)*W+iw)) ->
 (forall jh jw c,jh<TH -> jw<TW -> c<IC ->
   wk (((oc*TH+jh)*TW+jw)*IC+c)=wt (((c*OC+oc)*KH+wpc_tap KH ah PH jh)*KW+wpc_tap KW aw PW jw)) ->
 forall params,wpc_profile params -> forall v,
 TH*(TW*IC)<=tg_term_limit ->
 tc_words_valid wk -> tc_words_valid xn -> tc_words_small wk -> tc_words_small xn ->
 tc_output_related (tg_output_budget_at params (wpc_shape IC OC H W TH TW) wk xn b oc (QH*(W+TW-1)+QW)) (tg_source_chain (wpc_shape IC OC H W TH TW) wk xn b oc (QH*(W+TW-1)+QW)) v ->
 policy_finite v /\
 (Rabs (fp32_word_real v-wpc_exact IC OC H W KH KW PH PW wt x b oc (2*uh+ah) (2*uw+aw))<=
  wpc_exact_factor (mma_tf32_rounding_allowances params) (TH*(TW*IC))*
   wpc_magnitude IC OC H W KH KW PH PW wt x b oc (2*uh+ah) (2*uw+aw)+bpow radix2 (-60))%R.
Proof.
 intros IC OC H W KH KW PH PW ah aw wt x wk xn b oc uh uw TH TW QH QW Ic Hp Wp Th Tw Qh Qw Nhwc Krsc params Profile v Terms WV XV WS XS Related.
 destruct (wpc_published_exact_at params Profile (wpc_shape IC OC H W TH TW) wk xn b oc (QH*(W+TW-1)+QW) v
   ltac:(rewrite wpc_shape_terms;exact Terms) WV XV WS XS Related) as [F E].
 destruct (wpc_exact_phase IC OC H W KH KW PH PW ah aw wt x wk xn b oc uh uw Ic Hp Wp Th Tw Qh Qw Nhwc Krsc)
   as [Ex Mag].
 fold TH TW QH QW in Ex,Mag.
 rewrite Ex,Mag,wpc_shape_terms in E;exact (conj F E).
Qed.

(** At the wgmma envelope: 20 allowances per k8 instruction. *)
Corollary wpc_published_transposed_wgmma : forall IC OC H W KH KW PH PW ah aw (wt x wk xn:nat->Z) b oc uh uw,
 let TH:=wpc_taps KH ah PH in let TW:=wpc_taps KW aw PW in
 let QH:=uh+wpc_offset ah PH in let QW:=uw+wpc_offset aw PW in
 0<IC -> 0<H -> 0<W -> 0<TH -> 0<TW -> QH<H+TH-1 -> QW<W+TW-1 ->
 (forall ih iw c,ih<H -> iw<W -> c<IC -> xn (((b*H+ih)*W+iw)*IC+c)=x (((b*IC+c)*H+ih)*W+iw)) ->
 (forall jh jw c,jh<TH -> jw<TW -> c<IC ->
   wk (((oc*TH+jh)*TW+jw)*IC+c)=wt (((c*OC+oc)*KH+wpc_tap KH ah PH jh)*KW+wpc_tap KW aw PW jw)) ->
 forall v,
 TH*(TW*IC)<=tg_term_limit ->
 tc_words_valid wk -> tc_words_valid xn -> tc_words_small wk -> tc_words_small xn ->
 tc_output_related (tg_output_budget_at wgmma_tf32_documented_parameters (wpc_shape IC OC H W TH TW) wk xn b oc (QH*(W+TW-1)+QW)) (tg_source_chain (wpc_shape IC OC H W TH TW) wk xn b oc (QH*(W+TW-1)+QW)) v ->
 policy_finite v /\
 (Rabs (fp32_word_real v-wpc_exact IC OC H W KH KW PH PW wt x b oc (2*uh+ah) (2*uw+aw))<=
  wpc_exact_factor 20 (TH*(TW*IC))*wpc_magnitude IC OC H W KH KW PH PW wt x b oc (2*uh+ah) (2*uw+aw)+bpow radix2 (-60))%R.
Proof.
 intros IC OC H W KH KW PH PW ah aw wt x wk xn b oc uh uw TH TW QH QW Ic Hp Wp Th Tw Qh Qw Nhwc Krsc.
 exact (wpc_published_transposed IC OC H W KH KW PH PW ah aw wt x wk xn b oc uh uw Ic Hp Wp Th Tw Qh Qw Nhwc Krsc
   wgmma_tf32_documented_parameters wpc_profile_wgmma).
Qed.

(** ** Every output of the transposed convolution is one phase word
    Output [o] of an axis of extent [n], kernel [k], padding [p] and output padding [op] is output [o/2 + off] of
    phase [o mod 2], which the stage computes when it is below [n + T - 1]. [wpc_coversb] checks this for every
    output of the axis; it holds for the geometries of #36, #2, #16, #5, #91 and #93 ([wpc_covers_l2]). *)
Definition wpc_out n k p op := (n-1)*2+k+op-2*p.
Definition wpc_coversb n k p op :=
 forallb (fun o=>(0<?wpc_taps k (o mod 2) p) && (o/2+wpc_offset (o mod 2) p<?n+wpc_taps k (o mod 2) p-1))
   (seq 0 (wpc_out n k p op)).
Lemma wpc_coversb_sound : forall n k p op,wpc_coversb n k p op=true -> forall o,o<wpc_out n k p op ->
 0<wpc_taps k (o mod 2) p /\ o/2+wpc_offset (o mod 2) p<n+wpc_taps k (o mod 2) p-1.
Proof.
 intros n k p op C o O;unfold wpc_coversb in C;rewrite forallb_forall in C.
 specialize (C o ltac:(apply in_seq;lia));apply andb_true_iff in C as [A B].
 apply Nat.ltb_lt in A;apply Nat.ltb_lt in B;exact (conj A B).
Qed.
(** #36, #2, #16: 128, k3 p1 op1; #5: 256, k4 p1 op1; #91: 64, k4 p1 op1; #93: 64, k4 p0 op0. *)
Lemma wpc_covers_l2 : wpc_coversb 128 3 1 1=true /\ wpc_coversb 256 4 1 1=true /\ wpc_coversb 64 4 1 1=true /\
 wpc_coversb 64 4 0 0=true.
Proof. repeat split;vm_compute;reflexivity. Qed.

(** The composed relation at every output [(oh, ow)] of the transposed convolution: the word phase
    [(oh mod 2, ow mod 2)] publishes at its output [(oh/2 + off_h, ow/2 + off_w)] is within the envelope of the
    transposed convolution's exact sum at [(oh, ow)]. *)
Theorem wpc_output_transposed : forall params,wpc_profile params ->
 forall IC OC H W KH KW PH PW OPH OPW (wt x wk xn:nat->Z) b oc oh ow v,
 0<IC -> 0<H -> 0<W -> wpc_coversb H KH PH OPH=true -> wpc_coversb W KW PW OPW=true ->
 oh<wpc_out H KH PH OPH -> ow<wpc_out W KW PW OPW ->
 let ah:=oh mod 2 in let aw:=ow mod 2 in
 let TH:=wpc_taps KH ah PH in let TW:=wpc_taps KW aw PW in
 (forall ih iw c,ih<H -> iw<W -> c<IC -> xn (((b*H+ih)*W+iw)*IC+c)=x (((b*IC+c)*H+ih)*W+iw)) ->
 (forall jh jw c,jh<TH -> jw<TW -> c<IC ->
   wk (((oc*TH+jh)*TW+jw)*IC+c)=wt (((c*OC+oc)*KH+wpc_tap KH ah PH jh)*KW+wpc_tap KW aw PW jw)) ->
 TH*(TW*IC)<=tg_term_limit ->
 tc_words_valid wk -> tc_words_valid xn -> tc_words_small wk -> tc_words_small xn ->
 let s:=wpc_shape IC OC H W TH TW in
 let pos:=(oh/2+wpc_offset ah PH)*(W+TW-1)+(ow/2+wpc_offset aw PW) in
 tc_output_related (tg_output_budget_at params s wk xn b oc pos) (tg_source_chain s wk xn b oc pos) v ->
 policy_finite v /\
 (Rabs (fp32_word_real v-wpc_exact IC OC H W KH KW PH PW wt x b oc oh ow)<=
  wpc_exact_factor (mma_tf32_rounding_allowances params) (TH*(TW*IC))*
   wpc_magnitude IC OC H W KH KW PH PW wt x b oc oh ow+bpow radix2 (-60))%R.
Proof.
 intros params Profile IC OC H W KH KW PH PW OPH OPW wt x wk xn b oc oh ow v Ic Hp Wp CH CW OH OW ah aw TH TW
   Nhwc Krsc Terms WV XV WS XS s pos Related.
 destruct (wpc_coversb_sound _ _ _ _ CH oh OH) as [Th Qh].
 destruct (wpc_coversb_sound _ _ _ _ CW ow OW) as [Tw Qw].
 assert (Eh:oh=2*(oh/2)+ah) by (unfold ah;apply Nat.div_mod_eq).
 assert (Ew:ow=2*(ow/2)+aw) by (unfold aw;apply Nat.div_mod_eq).
 pose proof (wpc_published_transposed IC OC H W KH KW PH PW ah aw wt x wk xn b oc (oh/2) (ow/2)
   Ic Hp Wp Th Tw Qh Qw Nhwc Krsc params Profile v Terms WV XV WS XS Related) as R.
 rewrite <-Eh,<-Ew in R;exact R.
Qed.

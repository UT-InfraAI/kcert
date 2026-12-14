(** * The pair route: an IC-channel direct convolution as a 2*IC-channel one over pixel pairs (issue #1065).

    The im2col form of the direct wgmma conv (analyses/wgmma/WgmmaConvPlan.v [wc_im2colb]) needs 32-word K chunks;
    an [IC = 16] convolution (L2 #25) has 16-word ones. The pair route
    (bench/problems/kernelbench_l2_common/wgmma_pair.py) runs it as the unchanged direct wgmma conv stage over a
    32-channel geometry instead, reading the same NHWC words.

    The NHWC words of an [[N, IC, H, 2*W2]] input are the NHWC words of an [[N, 2*IC, H, W2]] input whose pixel [u]
    holds pixels [2u] and [2u+1] (channel [s*IC + c], [s < 2], is channel [c] of pixel [2u + s]). With no width
    padding and unit strides, output column [2u + a] ([a < 2]) of the direct convolution of filter width [KW] reads
    pixels [2u + a + q] for [q < KW], which are channels [s*IC + c] of the pairs [u + p] with [2p + s = a + q]. So
    the pair stage is the direct convolution of filter [(KH, KWP)], [KW + a <= 2*KWP], over the pair view, whose
    output channel [o2] of parity [a] and original channel [o] has the pair weight

      [wk[((o2*KH + r)*KWP + p)*(2*IC) + s*IC + c] = wt[((o*IC + c)*KH + r)*KW + (2p + s - a)]]
      when [a <= 2p + s] and [2p + s - a < KW], else [+0].

    This file composes the stage relation of that stage ([tc_output_related (tg_output_budget_at params s wk xn b o2 P)
    (tg_source_chain s wk xn b o2 P)], Tf32PipelineStage [wc_mixed_stage_sound]) into the direct convolution's:
    - [wpr_pair_sum]: per filter row, the [KWP] pair columns of [2] sides, the [+0] taps dropped, are the [KW]
      filter columns;
    - [wpr_exact_pair]: the exact sum and the magnitude of the pair stage's output [(oh, u)], channel [o2], over the
      NHWC and pair KRSC words are those of the direct convolution at [(oh, 2u + a)], channel [o], over the caller's
      words (any term function [F] with [F +0 _ = 0]: a [+0] weight word adds nothing);
    - [wpr_published_direct]: every published pair word is within
      [wpc_exact_factor allowances (KH*(KWP*(2*IC))) * magnitude + 2^-60] of the direct convolution's exact sum;
      [wpr_published_direct_wgmma] at [wgmma_tf32_documented_parameters];
    - [wpr_output_direct]: every output [(oh, ow)] of the direct convolution, [ow < 2*(W2 - KWP + 1)], is the word
      the pair stage publishes at [(oh, ow/2)] for parity [ow mod 2], within that envelope, for
      [KWP = KW/2 + 1] ([wpr_kwp_covers]).
    No hardware premise is added: the device premise enters through the stage relation. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Bool.Bool Arith.PeanoNat Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingUnits FloatingExpInput PolicySums PolicyOperations
 PolicyChains.
From Kcert.Analyses.tf32mma Require Import Tf32MmaTerms Tf32MmaChain Tf32MmaOperands Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvShape Tf32ConvOutput Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32SourceChain Tf32MmaNumerics Tf32ConvNumerics Tf32ConvExact Tf32ConvExactAt.
Import ListNotations.

(** ** The pair columns of one filter row *)
Open Scope R_scope.
(** The pair tap [(p, s)] of parity [a] is filter column [2p + s - a] when that is a column, else a [+0] word. *)
Definition wpr_validb a kw p s := ((a<=?2*p+s) && (2*p+s-a<?kw))%nat.

Lemma wpr_sum_zero : forall n,policy_sum n (fun _=>0%R)=0%R.
Proof. intros n;rewrite policy_sum_const;ring. Qed.

(** The [KWP] pair columns of [2] sides of parity [a] cover the [KW] filter columns once each. *)
Theorem wpr_pair_sum : forall a kw kwp (g:nat->R),(a<2)%nat -> (kw+a<=2*kwp)%nat ->
 policy_sum kwp (fun p=>policy_sum 2 (fun s=>if wpr_validb a kw p s then g (2*p+s-a)%nat else 0))=policy_sum kw g.
Proof.
 intros a kw kwp g A Cover.
 set (h:=fun j=>if ((a<=?j) && (j-a<?kw))%nat then g (j-a)%nat else 0).
 transitivity (policy_sum (kwp*2) h).
 { rewrite policy_sum_split;apply policy_sum_ext;intros p _;apply policy_sum_ext;intros s _.
   unfold h,wpr_validb;cbv beta;replace (p*2+s)%nat with (2*p+s)%nat by lia;reflexivity. }
 replace (kwp*2)%nat with (a+(kw+(kwp*2-a-kw)))%nat by lia.
 rewrite !policy_sum_add_range.
 rewrite (policy_sum_ext a h (fun _=>0))
   by (intros j J;unfold h;cbv beta;destruct (Nat.leb_spec a j);[lia|reflexivity]).
 rewrite (policy_sum_ext kw (fun j=>h (a+j)%nat) g).
 2:{ intros j J;unfold h;cbv beta;destruct (Nat.leb_spec a (a+j));[|lia].
     destruct (Nat.ltb_spec (a+j-a) kw);[|lia].
     cbn [andb];f_equal;lia. }
 rewrite (policy_sum_ext (kwp*2-a-kw) (fun j=>h (a+(kw+j))%nat) (fun _=>0)).
 2:{ intros j J;unfold h;cbv beta;destruct (Nat.leb_spec a (a+(kw+j)));[|reflexivity].
     destruct (Nat.ltb_spec (a+(kw+j)-a) kw);[lia|reflexivity]. }
 rewrite !wpr_sum_zero;ring.
Qed.

(** ** The pair stage over the NHWC and pair KRSC words *)
Open Scope nat_scope.
(** The NHWC form of the pair convolution: [nhwc.flattened] of the [2*IC]-channel, [(KH, KWP)] convolution with
    paddings [(PH, 0)] over the [W2]-pixel pair view (bench/problems/kernelbench_l2_common/wgmma_pair.pair_conv). *)
Definition wpr_shape ic oc2 h w2 kh kwp ph : tg_shape :=
 {|tg_out_channels:=oc2;tg_in_channels:=1;tg_depth:=1;tg_height:=h;tg_width:=w2*(2*ic);
   tg_kernel_d:=1;tg_kernel_h:=kh;tg_kernel_w:=kwp*(2*ic);tg_stride_d:=1;tg_stride_h:=1;tg_stride_w:=2*ic;
   tg_dilation_d:=1;tg_dilation_h:=1;tg_dilation_w:=1;tg_pad_d:=0;tg_pad_h:=ph;tg_pad_w:=0;
   tg_bias:=false;tg_weight_flipped:=false|}.

(** The direct convolution of the caller's words over a term function [F] of the weight and input words: input [x]
    NCHW [[N, IC, H, W]], weight [wt] [[OC, IC, KH, KW]], height padding [PH], no width padding, output [(oh, ow)] of
    image [b], channel [o]. *)
Definition wpr_sum ic h w kh kw ph (F:Z->Z->R) (wt x:nat->Z) b o oh ow : R :=
 policy_sum ic (fun c=>policy_sum kh (fun r=>policy_sum kw (fun q=>
   if tg_axis_inb ph h (oh+r) then F (wt (((o*ic+c)*kh+r)*kw+q)) (x (((b*ic+c)*h+(oh+r-ph))*w+(ow+q)))
   else 0%R))).
Definition wpr_exact ic h w kh kw ph :=
 wpr_sum ic h w kh kw ph (fun a c=>(fp32_word_real a*fp32_word_real c)%R).
Definition wpr_magnitude ic h w kh kw ph :=
 wpr_sum ic h w kh kw ph (fun a c=>(Rabs (fp32_word_real a)*Rabs (fp32_word_real c))%R).

Lemma wpr_divmod : forall a m r,r<m -> (a*m+r)/m=a /\ (a*m+r) mod m=r.
Proof.
 intros a m r R;split.
 - rewrite Nat.div_add_l by lia;rewrite Nat.div_small by exact R;lia.
 - rewrite Nat.add_comm,Nat.Div0.mod_add;apply Nat.mod_small;exact R.
Qed.

(** The shape facts of the pair form. *)
Lemma wpr_shape_taps : forall ic oc2 h w2 kh kwp ph,tg_taps (wpr_shape ic oc2 h w2 kh kwp ph)=kh*(kwp*(2*ic)).
Proof. intros;unfold tg_taps,wpr_shape;cbn [tg_kernel_d tg_kernel_h tg_kernel_w];lia. Qed.
Lemma wpr_shape_terms : forall ic oc2 h w2 kh kwp ph,tg_terms (wpr_shape ic oc2 h w2 kh kwp ph)=kh*(kwp*(2*ic)).
Proof. intros;unfold tg_terms;rewrite wpr_shape_taps;cbn [wpr_shape tg_in_channels];lia. Qed.
Lemma wpr_shape_out_w : forall ic oc2 h w2 kh kwp ph,0<ic -> 0<kwp -> kwp<=w2 ->
 tg_out_w (wpr_shape ic oc2 h w2 kh kwp ph)=w2-kwp+1.
Proof.
 intros IC OC2 H W2 KH KWP PH Ic Kp Le.
 unfold tg_out_w,tg_axis_out,wpr_shape;cbn [tg_width tg_kernel_w tg_stride_w tg_dilation_w tg_pad_w].
 assert (KWP*(2*IC)>=1) by nia.
 assert (KWP*(2*IC)<=W2*(2*IC)) by nia.
 replace (W2*(2*IC)+2*0-1*(KWP*(2*IC)-1)-1) with ((W2-KWP)*(2*IC)) by (rewrite Nat.mul_sub_distr_r;lia).
 rewrite Nat.div_mul by lia;lia.
Qed.
Lemma wpr_shape_out_h : forall ic oc2 h w2 kh kwp ph,0<kh -> kh<=h+2*ph ->
 tg_out_h (wpr_shape ic oc2 h w2 kh kwp ph)=h+2*ph-kh+1.
Proof.
 intros IC OC2 H W2 KH KWP PH Kh Le.
 unfold tg_out_h,tg_axis_out,wpr_shape;cbn [tg_height tg_kernel_h tg_stride_h tg_dilation_h tg_pad_h].
 rewrite Nat.div_1_r;lia.
Qed.

(** One term of the pair stage: term [k = r*(KWP*(2*IC)) + (p*(2*IC) + (s*IC + c))] at output [QH*(W2-KWP+1) + u]
    reads the pair weight word and input pixel [2(u + p) + s] of the original row [QH + r - PH]. *)
Lemma wpr_term : forall IC OC2 H W2 KH KWP PH (x wk xn:nat->Z) b o2 QH u,
 0<IC -> 0<KH -> 0<KWP -> KWP<=W2 -> KH<=H+2*PH -> QH<H+2*PH-KH+1 -> u<W2-KWP+1 ->
 (forall ih iw c,ih<H -> iw<2*W2 -> c<IC -> xn (((b*H+ih)*(2*W2)+iw)*IC+c)=x (((b*IC+c)*H+ih)*(2*W2)+iw)) ->
 forall (F:Z->Z->R) r p s c,r<KH -> p<KWP -> s<2 -> c<IC ->
 (if tg_insideb (wpr_shape IC OC2 H W2 KH KWP PH) (QH*(W2-KWP+1)+u) (r*(KWP*(2*IC))+(p*(2*IC)+(s*IC+c))) then
    F (wk (tg_weight_index (wpr_shape IC OC2 H W2 KH KWP PH) o2 (r*(KWP*(2*IC))+(p*(2*IC)+(s*IC+c)))))
      (xn (tg_input_index (wpr_shape IC OC2 H W2 KH KWP PH) b (QH*(W2-KWP+1)+u) (r*(KWP*(2*IC))+(p*(2*IC)+(s*IC+c)))))
  else 0%R)=
 if tg_axis_inb PH H (QH+r) then
   F (wk (((o2*KH+r)*KWP+p)*(2*IC)+(s*IC+c))) (x (((b*IC+c)*H+(QH+r-PH))*(2*W2)+(2*(u+p)+s)))
 else 0%R.
Proof.
 intros IC OC2 H W2 KH KWP PH x wk xn b o2 QH u Ic Kh Kp Le Lh Qh Qw Nhwc F r p s c R Pp Sd C.
 set (Sh:=wpr_shape IC OC2 H W2 KH KWP PH);set (P:=QH*(W2-KWP+1)+u);set (k:=r*(KWP*(2*IC))+(p*(2*IC)+(s*IC+c))).
 assert (STaps:tg_taps Sh=KH*(KWP*(2*IC))) by apply wpr_shape_taps.
 assert (STerms:tg_terms Sh=KH*(KWP*(2*IC))) by apply wpr_shape_terms.
 assert (SOw:tg_out_w Sh=W2-KWP+1) by (apply wpr_shape_out_w;assumption).
 assert (SOh:tg_out_h Sh=H+2*PH-KH+1) by (apply wpr_shape_out_h;assumption).
 assert (Lane:s*IC+c<2*IC) by nia.
 assert (Inner:p*(2*IC)+(s*IC+c)<KWP*(2*IC)) by nia.
 assert (Kt:k<KH*(KWP*(2*IC))) by (unfold k;nia).
 destruct (wpr_divmod r (KWP*(2*IC)) (p*(2*IC)+(s*IC+c)) Inner) as [Kdiv Kmod];fold k in Kdiv,Kmod.
 assert (Ch:tg_term_channel Sh k=0) by (unfold tg_term_channel;rewrite STaps;apply Nat.div_small;exact Kt).
 assert (Kw:tg_term_kw Sh k=p*(2*IC)+(s*IC+c)).
 { unfold tg_term_kw;rewrite STaps,(Nat.mod_small k) by exact Kt.
   unfold Sh,wpr_shape;cbn [tg_kernel_w];exact Kmod. }
 assert (Kh':tg_term_kh Sh k=r).
 { unfold tg_term_kh;rewrite STaps,(Nat.mod_small k) by exact Kt.
   unfold Sh,wpr_shape;cbn [tg_kernel_w tg_kernel_h];rewrite Kdiv;apply Nat.mod_small;exact R. }
 assert (Kd:tg_term_kd Sh k=0).
 { unfold tg_term_kd;rewrite STaps,(Nat.mod_small k) by exact Kt.
   unfold Sh,wpr_shape;cbn [tg_kernel_w tg_kernel_h];rewrite Kdiv;apply Nat.div_small;exact R. }
 destruct (wpr_divmod QH (W2-KWP+1) u Qw) as [Pdiv Pmod];fold P in Pdiv,Pmod.
 assert (Pw:tg_pos_w Sh P=u) by (unfold tg_pos_w;rewrite SOw;exact Pmod).
 assert (Ph:tg_pos_h Sh P=QH) by (unfold tg_pos_h;rewrite SOw,SOh,Pdiv;apply Nat.mod_small;exact Qh).
 assert (Pd:tg_pos_d Sh P=0) by (unfold tg_pos_d;rewrite SOw,SOh,Pdiv;apply Nat.div_small;exact Qh).
 assert (Spd:tg_spread_d Sh P k=0) by (unfold tg_spread_d;rewrite Pd,Kd;reflexivity).
 assert (Sph:tg_spread_h Sh P k=QH+r)
   by (unfold tg_spread_h;rewrite Ph,Kh';unfold Sh,wpr_shape;cbn [tg_stride_h tg_dilation_h];lia).
 assert (Spw:tg_spread_w Sh P k=(u+p)*(2*IC)+(s*IC+c))
   by (unfold tg_spread_w;rewrite Pw,Kw;unfold Sh,wpr_shape;cbn [tg_stride_w tg_dilation_w];nia).
 assert (Up:u+p<W2) by lia.
 assert (Wide:(u+p)*(2*IC)+(s*IC+c)<W2*(2*IC)) by nia.
 assert (Inside:tg_insideb Sh P k=tg_axis_inb PH H (QH+r)).
 { unfold tg_insideb;rewrite Spd,Sph,Spw.
   unfold Sh,wpr_shape;cbn [tg_pad_d tg_depth tg_pad_h tg_height tg_pad_w tg_width].
   unfold tg_axis_inb at 1 3.
   rewrite (proj2 (Nat.leb_le 0 ((u+p)*(2*IC)+(s*IC+c)))) by lia.
   rewrite (proj2 (Nat.ltb_lt ((u+p)*(2*IC)+(s*IC+c)) (0+W2*(2*IC)))) by lia.
   destruct (tg_axis_inb PH H (QH+r));reflexivity. }
 rewrite Inside.
 destruct (tg_axis_inb PH H (QH+r)) eqn:InH;[|reflexivity].
 unfold tg_axis_inb in InH;apply andb_true_iff in InH as [H1 H2];apply Nat.leb_le in H1;apply Nat.ltb_lt in H2.
 f_equal.
 - unfold tg_weight_index;change (tg_weight_flipped Sh) with false;cbv iota;rewrite STerms.
   f_equal;unfold k;ring.
 - unfold tg_input_index;rewrite Ch,Spd,Sph,Spw;unfold tg_input_at,tg_plane;unfold Sh,wpr_shape;
   cbn [tg_in_channels tg_depth tg_height tg_width tg_pad_d tg_pad_h tg_pad_w].
   rewrite <-Nhwc by lia;f_equal.
   set (ih:=QH+r-PH).
   rewrite !Nat.sub_0_r.
   ring.
Qed.

(** The exact-sum shape of the pair stage's output [QH*(W2-KWP+1) + u], channel [o2] of parity [a], is the direct
    convolution's at [(QH, 2u + a)], channel [o], for any term function [F] with [F +0 _ = 0]. *)
Theorem wpr_terms : forall IC OC2 KH KW KWP H W2 PH a (wt x wk xn:nat->Z) b o o2 QH u,
 0<IC -> 0<KH -> 0<KWP -> KWP<=W2 -> KH<=H+2*PH -> QH<H+2*PH-KH+1 -> u<W2-KWP+1 -> a<2 -> KW+a<=2*KWP ->
 (forall ih iw c,ih<H -> iw<2*W2 -> c<IC -> xn (((b*H+ih)*(2*W2)+iw)*IC+c)=x (((b*IC+c)*H+ih)*(2*W2)+iw)) ->
 (forall r p s c,r<KH -> p<KWP -> s<2 -> c<IC ->
   wk (((o2*KH+r)*KWP+p)*(2*IC)+(s*IC+c))=
   if wpr_validb a KW p s then wt (((o*IC+c)*KH+r)*KW+(2*p+s-a)) else 0%Z) ->
 forall F:Z->Z->R,(forall v,F 0%Z v=0%R) ->
 policy_sum (tg_terms (wpr_shape IC OC2 H W2 KH KWP PH)) (fun k=>
   if tg_insideb (wpr_shape IC OC2 H W2 KH KWP PH) (QH*(W2-KWP+1)+u) k then
     F (wk (tg_weight_index (wpr_shape IC OC2 H W2 KH KWP PH) o2 k))
       (xn (tg_input_index (wpr_shape IC OC2 H W2 KH KWP PH) b (QH*(W2-KWP+1)+u) k))
   else 0%R)=
 wpr_sum IC H (2*W2) KH KW PH F wt x b o QH (2*u+a).
Proof.
 intros IC OC2 KH KW KWP H W2 PH a wt x wk xn b o o2 QH u Ic Kh Kp Le Lh Qh Qw A Cover Nhwc Krsc F Zero.
 pose proof (wpr_term IC OC2 H W2 KH KWP PH x wk xn b o2 QH u Ic Kh Kp Le Lh Qh Qw Nhwc F) as Term.
 set (G:=fun r q=>policy_sum IC (fun c=>F (wt (((o*IC+c)*KH+r)*KW+q))
   (x (((b*IC+c)*H+(QH+r-PH))*(2*W2)+(2*u+a+q))))).
 (* the direct side: the channel sum innermost *)
 transitivity (policy_sum KH (fun r=>if tg_axis_inb PH H (QH+r) then policy_sum KW (fun q=>G r q) else 0%R)).
 2:{ unfold wpr_sum;rewrite policy_sum_swap;apply policy_sum_ext;intros r _.
     rewrite policy_sum_swap;destruct (tg_axis_inb PH H (QH+r)).
     - apply policy_sum_ext;intros q _;unfold G;reflexivity.
     - symmetry;rewrite (policy_sum_ext KW _ (fun _=>0%R)) by (intros;apply wpr_sum_zero);apply wpr_sum_zero. }
 rewrite wpr_shape_terms,policy_sum_split.
 apply policy_sum_ext;intros r R.
 rewrite policy_sum_split;cbv beta.
 destruct (tg_axis_inb PH H (QH+r)) eqn:InH.
 2:{ rewrite (policy_sum_ext KWP _ (fun _=>0%R));[apply wpr_sum_zero|].
     intros p Pp;rewrite policy_sum_split;cbv beta.
     rewrite (policy_sum_ext 2 _ (fun _=>0%R));[apply wpr_sum_zero|].
     intros s Sd;rewrite (policy_sum_ext IC _ (fun _=>0%R));[apply wpr_sum_zero|].
     intros c C;rewrite (Term r p s c R Pp Sd C),InH;reflexivity. }
 rewrite <-(wpr_pair_sum a KW KWP (fun q=>G r q) A Cover).
 apply policy_sum_ext;intros p Pp.
 rewrite policy_sum_split;cbv beta.
 apply policy_sum_ext;intros s Sd.
 destruct (wpr_validb a KW p s) eqn:V.
 - unfold G;apply policy_sum_ext;intros c C.
   rewrite (Term r p s c R Pp Sd C),InH,(Krsc r p s c R Pp Sd C),V.
   unfold wpr_validb in V;apply andb_true_iff in V as [V1 _];apply Nat.leb_le in V1.
   replace (2*u+a+(2*p+s-a)) with (2*(u+p)+s) by lia;reflexivity.
 - rewrite (policy_sum_ext IC _ (fun _=>0%R));[apply wpr_sum_zero|].
   intros c C.
   rewrite (Term r p s c R Pp Sd C),InH,(Krsc r p s c R Pp Sd C),V;apply Zero.
Qed.

Open Scope R_scope.
Lemma wpr_exact_zero : forall v,fp32_word_real 0%Z*fp32_word_real v=0.
Proof. intros v;change (fp32_word_real 0%Z) with 0;ring. Qed.
Lemma wpr_magnitude_zero : forall v,Rabs (fp32_word_real 0%Z)*Rabs (fp32_word_real v)=0.
Proof. intros v;change (fp32_word_real 0%Z) with 0;rewrite Rabs_R0;ring. Qed.
Open Scope nat_scope.

Theorem wpr_exact_pair : forall IC OC2 KH KW KWP H W2 PH a (wt x wk xn:nat->Z) b o o2 QH u,
 0<IC -> 0<KH -> 0<KWP -> KWP<=W2 -> KH<=H+2*PH -> QH<H+2*PH-KH+1 -> u<W2-KWP+1 -> a<2 -> KW+a<=2*KWP ->
 (forall ih iw c,ih<H -> iw<2*W2 -> c<IC -> xn (((b*H+ih)*(2*W2)+iw)*IC+c)=x (((b*IC+c)*H+ih)*(2*W2)+iw)) ->
 (forall r p s c,r<KH -> p<KWP -> s<2 -> c<IC ->
   wk (((o2*KH+r)*KWP+p)*(2*IC)+(s*IC+c))=
   if wpr_validb a KW p s then wt (((o*IC+c)*KH+r)*KW+(2*p+s-a)) else 0%Z) ->
 tg_exact (wpr_shape IC OC2 H W2 KH KWP PH) wk xn b o2 (QH*(W2-KWP+1)+u)=
   wpr_exact IC H (2*W2) KH KW PH wt x b o QH (2*u+a) /\
 tg_magnitude (wpr_shape IC OC2 H W2 KH KWP PH) wk xn b o2 (QH*(W2-KWP+1)+u)=
   wpr_magnitude IC H (2*W2) KH KW PH wt x b o QH (2*u+a).
Proof.
 intros IC OC2 KH KW KWP H W2 PH a wt x wk xn b o o2 QH u Ic Kh Kp Le Lh Qh Qw A Cover Nhwc Krsc.
 split;[unfold tg_exact,wpr_exact|unfold tg_magnitude,wpr_magnitude].
 - exact (wpr_terms IC OC2 KH KW KWP H W2 PH a wt x wk xn b o o2 QH u Ic Kh Kp Le Lh Qh Qw A Cover Nhwc Krsc
     (fun a c=>(fp32_word_real a*fp32_word_real c)%R) wpr_exact_zero).
 - exact (wpr_terms IC OC2 KH KW KWP H W2 PH a wt x wk xn b o o2 QH u Ic Kh Kp Le Lh Qh Qw A Cover Nhwc Krsc
     (fun a c=>(Rabs (fp32_word_real a)*Rabs (fp32_word_real c))%R) wpr_magnitude_zero).
Qed.

(** Every published pair word at output [QH*(W2-KWP+1) + u], channel [o2] of parity [a], is within the closed-form
    envelope of the direct convolution's exact sum at [(QH, 2u + a)], channel [o]. *)
Theorem wpr_published_direct : forall IC OC2 KH KW KWP H W2 PH a (wt x wk xn:nat->Z) b o o2 QH u,
 0<IC -> 0<KH -> 0<KWP -> KWP<=W2 -> KH<=H+2*PH -> QH<H+2*PH-KH+1 -> u<W2-KWP+1 -> a<2 -> KW+a<=2*KWP ->
 (forall ih iw c,ih<H -> iw<2*W2 -> c<IC -> xn (((b*H+ih)*(2*W2)+iw)*IC+c)=x (((b*IC+c)*H+ih)*(2*W2)+iw)) ->
 (forall r p s c,r<KH -> p<KWP -> s<2 -> c<IC ->
   wk (((o2*KH+r)*KWP+p)*(2*IC)+(s*IC+c))=
   if wpr_validb a KW p s then wt (((o*IC+c)*KH+r)*KW+(2*p+s-a)) else 0%Z) ->
 forall params,wpc_profile params -> forall v,
 KH*(KWP*(2*IC))<=tg_term_limit ->
 tc_words_valid wk -> tc_words_valid xn -> tc_words_small wk -> tc_words_small xn ->
 tc_output_related
   (tg_output_budget_at params (wpr_shape IC OC2 H W2 KH KWP PH) wk xn b o2 (QH*(W2-KWP+1)+u))
   (tg_source_chain (wpr_shape IC OC2 H W2 KH KWP PH) wk xn b o2 (QH*(W2-KWP+1)+u)) v ->
 policy_finite v /\
 (Rabs (fp32_word_real v-wpr_exact IC H (2*W2) KH KW PH wt x b o QH (2*u+a))<=
  wpc_exact_factor (mma_tf32_rounding_allowances params) (KH*(KWP*(2*IC)))*
   wpr_magnitude IC H (2*W2) KH KW PH wt x b o QH (2*u+a)+bpow radix2 (-60))%R.
Proof.
 intros IC OC2 KH KW KWP H W2 PH a wt x wk xn b o o2 QH u Ic Kh Kp Le Lh Qh Qw A Cover Nhwc Krsc params Profile v Terms
   WV XV WS XS Related.
 destruct (wpc_published_exact_at params Profile (wpr_shape IC OC2 H W2 KH KWP PH) wk xn b o2 (QH*(W2-KWP+1)+u) v
   ltac:(rewrite wpr_shape_terms;exact Terms) WV XV WS XS Related) as [F E].
 destruct (wpr_exact_pair IC OC2 KH KW KWP H W2 PH a wt x wk xn b o o2 QH u Ic Kh Kp Le Lh Qh Qw A Cover Nhwc Krsc)
   as [Ex Mag].
 rewrite wpr_shape_terms,Ex,Mag in E;exact (conj F E).
Qed.

(** At the wgmma envelope: 20 allowances per k8 instruction. *)
Corollary wpr_published_direct_wgmma : forall IC OC2 KH KW KWP H W2 PH a (wt x wk xn:nat->Z) b o o2 QH u,
 0<IC -> 0<KH -> 0<KWP -> KWP<=W2 -> KH<=H+2*PH -> QH<H+2*PH-KH+1 -> u<W2-KWP+1 -> a<2 -> KW+a<=2*KWP ->
 (forall ih iw c,ih<H -> iw<2*W2 -> c<IC -> xn (((b*H+ih)*(2*W2)+iw)*IC+c)=x (((b*IC+c)*H+ih)*(2*W2)+iw)) ->
 (forall r p s c,r<KH -> p<KWP -> s<2 -> c<IC ->
   wk (((o2*KH+r)*KWP+p)*(2*IC)+(s*IC+c))=
   if wpr_validb a KW p s then wt (((o*IC+c)*KH+r)*KW+(2*p+s-a)) else 0%Z) ->
 forall v,
 KH*(KWP*(2*IC))<=tg_term_limit ->
 tc_words_valid wk -> tc_words_valid xn -> tc_words_small wk -> tc_words_small xn ->
 tc_output_related
   (tg_output_budget_at wgmma_tf32_documented_parameters (wpr_shape IC OC2 H W2 KH KWP PH) wk xn b o2 (QH*(W2-KWP+1)+u))
   (tg_source_chain (wpr_shape IC OC2 H W2 KH KWP PH) wk xn b o2 (QH*(W2-KWP+1)+u)) v ->
 policy_finite v /\
 (Rabs (fp32_word_real v-wpr_exact IC H (2*W2) KH KW PH wt x b o QH (2*u+a))<=
  wpc_exact_factor 20 (KH*(KWP*(2*IC)))*wpr_magnitude IC H (2*W2) KH KW PH wt x b o QH (2*u+a)+bpow radix2 (-60))%R.
Proof.
 intros IC OC2 KH KW KWP H W2 PH a wt x wk xn b o o2 QH u Ic Kh Kp Le Lh Qh Qw A Cover Nhwc Krsc.
 exact (wpr_published_direct IC OC2 KH KW KWP H W2 PH a wt x wk xn b o o2 QH u Ic Kh Kp Le Lh Qh Qw A Cover Nhwc Krsc
   wgmma_tf32_documented_parameters wpc_profile_wgmma).
Qed.

(** ** Every output of the direct convolution is one pair word
    With [KWP = KW/2 + 1] both parities are covered ([KW + 1 <= 2*KWP]); output [(oh, ow)], [ow < 2*(W2-KWP+1)],
    is the word of parity [ow mod 2] at pair column [ow/2], published by the pair stage at channel [o2 (ow mod 2)]
    (#25: [o2 a = a*OC + o]). #25: [KW = 3], [KWP = 2], [W2 = 128]. *)
Lemma wpr_kwp_covers : forall kw a,a<2 -> kw+a<=2*(kw/2+1).
Proof. intros kw a A;pose proof (Nat.div_mod_eq kw 2);pose proof (Nat.mod_upper_bound kw 2 ltac:(lia));lia. Qed.

Theorem wpr_output_direct : forall params,wpc_profile params ->
 forall IC OC2 KH KW H W2 PH (wt x wk xn:nat->Z) b o (o2:nat->nat) oh ow v,
 0<IC -> 0<KH -> KW/2+1<=W2 -> KH<=H+2*PH -> oh<H+2*PH-KH+1 -> ow<2*(W2-(KW/2+1)+1) ->
 (forall ih iw c,ih<H -> iw<2*W2 -> c<IC -> xn (((b*H+ih)*(2*W2)+iw)*IC+c)=x (((b*IC+c)*H+ih)*(2*W2)+iw)) ->
 (forall r p s c,r<KH -> p<KW/2+1 -> s<2 -> c<IC ->
   wk (((o2 (ow mod 2)*KH+r)*(KW/2+1)+p)*(2*IC)+(s*IC+c))=
   if wpr_validb (ow mod 2) KW p s then wt (((o*IC+c)*KH+r)*KW+(2*p+s-ow mod 2)) else 0%Z) ->
 KH*((KW/2+1)*(2*IC))<=tg_term_limit ->
 tc_words_valid wk -> tc_words_valid xn -> tc_words_small wk -> tc_words_small xn ->
 tc_output_related
   (tg_output_budget_at params (wpr_shape IC OC2 H W2 KH (KW/2+1) PH) wk xn b (o2 (ow mod 2))
     (oh*(W2-(KW/2+1)+1)+ow/2))
   (tg_source_chain (wpr_shape IC OC2 H W2 KH (KW/2+1) PH) wk xn b (o2 (ow mod 2)) (oh*(W2-(KW/2+1)+1)+ow/2)) v ->
 policy_finite v /\
 (Rabs (fp32_word_real v-wpr_exact IC H (2*W2) KH KW PH wt x b o oh ow)<=
  wpc_exact_factor (mma_tf32_rounding_allowances params) (KH*((KW/2+1)*(2*IC)))*
   wpr_magnitude IC H (2*W2) KH KW PH wt x b o oh ow+bpow radix2 (-60))%R.
Proof.
 intros params Profile IC OC2 KH KW H W2 PH wt x wk xn b o o2 oh ow v Ic Kh Le Lh Oh Ow Nhwc Krsc Terms WV XV WS XS
   Related.
 assert (A:ow mod 2<2) by (apply Nat.mod_upper_bound;lia).
 assert (Ew:ow=2*(ow/2)+ow mod 2) by apply Nat.div_mod_eq.
 assert (U:ow/2<W2-(KW/2+1)+1) by lia.
 pose proof (wpr_published_direct IC OC2 KH KW (KW/2+1) H W2 PH (ow mod 2) wt x wk xn b o (o2 (ow mod 2)) oh (ow/2)
   Ic Kh ltac:(lia) Le Lh Oh U A (wpr_kwp_covers KW (ow mod 2) A) Nhwc Krsc params Profile v Terms WV XV WS XS Related)
   as R.
 rewrite <-Ew in R;exact R.
Qed.

(** The #25 geometry: [IC = 16], [3 x 3], [256 x 256], no padding; the pair stage has [K = 192] terms. *)
Lemma wpr_l2_25 : 3/2+1=2 /\ 3/2+1<=128 /\ 3<=256+2*0 /\ 3*((3/2+1)*(2*16))=192 /\
 192<=tg_term_limit /\ 2*(128-(3/2+1)+1)=256-3+1.
Proof. unfold tg_term_limit;repeat split;cbv;lia. Qed.

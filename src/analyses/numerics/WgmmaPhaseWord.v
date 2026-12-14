(** Per-word interface between the phase workspaces and the package tails.
    The exact sum and magnitude use the original FP32 words. The published
    relation uses the rounded words actually read by the convolution. *)
From Stdlib Require Import ZArith Reals Lia.
From Flocq.Core Require Import Core.
From Kcert.Spec.target Require Import WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Spec.numerics Require Import FloatingExpInput PolicyOperations.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics
 Tf32ConvPrerounded Tf32ConvExactAt WgmmaPhaseConv.

Open Scope nat_scope.

Definition wpc_rounded_stage s wk xn b oc pos v :=
 exists weights inputs batches,
   tg_shape_validb s = true /\ b < batches /\ oc < tg_out_channels s /\
   tp_written (tg_out_channels s * tg_terms s) wk weights /\
   tp_written (batches * (tg_in_channels s * tg_plane s)) xn inputs /\
   tc_output_related (tg_output_budget_at wgmma_tf32_documented_parameters s weights inputs b oc pos)
                     (tg_source_chain s weights inputs b oc pos) v.

Lemma wpc_unrounded_stage : forall s wk xn b oc pos v,
 tc_words_valid wk -> tc_words_valid xn -> wpc_rounded_stage s wk xn b oc pos v ->
 tc_output_related (tg_output_budget_at wgmma_tf32_documented_parameters s wk xn b oc pos)
                   (tg_source_chain s wk xn b oc pos) v.
Proof.
 intros s wk xn b oc pos v WV XV (weights & inputs & batches & SV & B & C & WW & WX & Rel).
 eapply tp_workspace_output_related_at; eassumption.
Qed.

Definition wpc_output_terms ic kh kw ph pw oh ow :=
 wpc_taps kh (oh mod 2) ph * (wpc_taps kw (ow mod 2) pw * ic).

Definition wpc_output_error ic oc h w kh kw ph pw wt x b c oh ow :=
 (wpc_exact_factor 20 (wpc_output_terms ic kh kw ph pw oh ow) *
  wpc_magnitude ic oc h w kh kw ph pw wt x b c oh ow + bpow radix2 (-60))%R.

Definition wpc_phase_word ic oc h w kh kw ph pw oph opw (wt x:nat->Z) b c oh ow v :=
 let ah := oh mod 2 in let aw := ow mod 2 in
 let th := wpc_taps kh ah ph in let tw := wpc_taps kw aw pw in
 let s := wpc_shape ic oc h w th tw in
 let pos := (oh/2+wpc_offset ah ph)*(w+tw-1)+(ow/2+wpc_offset aw pw) in
 0<ic /\ 0<h /\ 0<w /\ wpc_coversb h kh ph oph=true /\ wpc_coversb w kw pw opw=true /\
 oh<wpc_out h kh ph oph /\ ow<wpc_out w kw pw opw /\ th*(tw*ic)<=tg_term_limit /\
 exists wk xn, tc_words_valid wk /\ tc_words_valid xn /\ tc_words_small wk /\ tc_words_small xn /\
 (forall ih iw i, ih<h -> iw<w -> i<ic ->
    xn (((b*h+ih)*w+iw)*ic+i) = x (((b*ic+i)*h+ih)*w+iw)) /\
 (forall j k i, j<th -> k<tw -> i<ic ->
    wk (((c*th+j)*tw+k)*ic+i) = wt (((i*oc+c)*kh+wpc_tap kh ah ph j)*kw+wpc_tap kw aw pw k)) /\
 wpc_rounded_stage s wk xn b c pos v.

Theorem wpc_phase_word_bound : forall ic oc h w kh kw ph pw oph opw wt x b c oh ow v,
 wpc_phase_word ic oc h w kh kw ph pw oph opw wt x b c oh ow v ->
 policy_finite v /\
 (Rabs (fp32_word_real v - wpc_exact ic oc h w kh kw ph pw wt x b c oh ow) <=
  wpc_output_error ic oc h w kh kw ph pw wt x b c oh ow)%R.
Proof.
 intros ic oc h w kh kw ph pw oph opw wt x b c oh ow v
   (Ic & H & W & CH & CW & OH & OW & K & wk & xn & WV & XV & WS & XS & X & T & Stage).
 exact (wpc_output_transposed wgmma_tf32_documented_parameters wpc_profile_wgmma
   ic oc h w kh kw ph pw oph opw wt x wk xn b c oh ow v Ic H W CH CW OH OW
   X T K WV XV WS XS (wpc_unrounded_stage _ _ _ _ _ _ _ WV XV Stage)).
Qed.

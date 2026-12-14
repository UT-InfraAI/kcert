(** Signed strict-FP32 attention with a caller-checked product-mass bound.
    Both subnormal inputs and zero are admitted on this path. *)
From Stdlib Require Import Reals.Reals ZArith.ZArith Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget.
From Kcert.Spec.numerics Require Import FloatingUnits FloatingExpInput FloatingApproxRounding
 PolicyOperations PolicySums PolicyChains PolicySoftmax.
From Kcert.Analyses.attention Require Import SdpaNormGuard.
From Kcert.Numerics.attention Require Import NormGuard DirectSoftmax WideScore Tf32Score Tile64 RowOutput WarpSoftmax512.
Open Scope R_scope.

Definition sdpa_norm_post (scale:option Z) dot := match scale with Some w=>policy_multiply dot w|None=>dot end.
Lemma sdpa_norm_strict_logit : forall d q k qc kc mass scale,(d<=128)%nat -> (0<=mass<=128)%Z ->
 (qc*kc<=mass*mass)%Z ->
 sdpa_norm_rowb d (fun i=>Some(q i)) qc=true -> sdpa_norm_rowb d (fun i=>Some(k i)) kc=true ->
 (forall i,(i<d)%nat -> policy_finite(q i) /\ policy_finite(k i)) ->
 (forall w,scale=Some w -> policy_finite w /\ Rabs(fp32_word_real w)<=1) ->
 (match scale with Some w=>Rabs(fp32_word_real w)|None=>1 end)*IZR mass<=16 ->
 let score:=sdpa_norm_post scale (policy_fma_chain q k d) in
 policy_finite score /\ -33/2<=fp32_word_real score<= -33/2+33.
Proof.
 intros d q k qc kc mass scale D Range Caps Q K Words Scale Bound score.
 pose proof (sdpa_norm_row_cauchy _ _ _ _ _ mass Words Q K ltac:(lia)) as P.
 destruct Range as [M0 M1];apply IZR_le in M0,M1.
 destruct (sdpa_wide_chain d q k D Words ltac:(lra)) as [Fin [_ Size]].
 destruct scale as [w|].
 - destruct(Scale w eq_refl)as[F S]. cbn in Bound.
   assert(E:Rabs(fp32_word_real(policy_fma_chain q k d)*fp32_word_real w)<=16+13/10000).
   { rewrite Rabs_mult;pose proof(Rabs_pos(fp32_word_real w));nra. }
   destruct(policy_multiply_error _ _ Fin F ltac:(unfold policy_overflow;lra))as[Fine [_ Error]].
   split;[exact Fine|]. unfold score,sdpa_norm_post;rewrite fp32_u_value,policy_tiny_value in Error.
   pose proof E as EE;apply Rabs_le_inv in EE,Error;lra.
 - cbn in Bound. split;[exact Fin|]. unfold score,sdpa_norm_post;apply Rabs_le_inv in Size;lra.
Qed.

Theorem sdpa_norm_strict_row : forall (gpt:bool) packet keys d q k v qc kc mass scale radius,
 (d<=128)%nat -> (0<keys<=16384)%nat -> (gpt=true -> (keys<=512 /\ (packet=1 \/ packet=4))%nat) ->
 (0<=mass<=128 /\ qc*kc<=mass*mass)%Z -> 1<=radius<=4 ->
 sdpa_norm_rowb d (fun i=>Some(q i)) qc=true ->
 (forall j,(j<keys)%nat -> sdpa_norm_rowb d (fun i=>Some(k j i)) kc=true) ->
 (forall j i,(j<keys)%nat -> (i<d)%nat -> policy_finite(q i)/\policy_finite(k j i)) ->
 (forall w,scale=Some w -> policy_finite w /\ Rabs(fp32_word_real w)<=1) ->
 (match scale with Some w=>Rabs(fp32_word_real w)|None=>1 end)*IZR mass<=16 ->
 (forall j,(j<(if gpt then 512 else keys))%nat -> policy_finite(v j) /\ Rabs(fp32_word_real(v j))<=radius) ->
 let score j:=sdpa_norm_post scale (policy_fma_chain q (k j) d) in
 let fused:=attention_output (sdpa_key_width keys) score v (sdpa_tiles keys) in
 let source:=if gpt then policy_fma_chain (gpt512_probability packet keys score) v 512
             else policy_fma_chain (sdpa_safe_probability keys score) v keys in
 policy_finite fused /\ policy_finite source /\ Rabs(fp32_word_real fused-fp32_word_real source)<=62/10000*radius.
Proof.
 intros gpt packet keys d q k v qc kc mass scale radius D K G [Range Caps] R Q Kn Words Scale Bound V score fused out.
 assert (Scores:forall j,(j<keys)%nat -> policy_finite(score j) /\ -33/2<=fp32_word_real(score j)<= -33/2+33).
 { intros j J;apply (sdpa_norm_strict_logit d q (k j) qc kc mass scale);auto. }
 assert (Equal:forall j,(j<keys)%nat -> policy_finite(score j) /\ (-33/2<=fp32_word_real(score j)<= -33/2+33) /\
                   Rabs(fp32_word_real(score j)-fp32_word_real(score j))<=1/100000).
 { intros j J;destruct(Scores j J)as [A B];split;[exact A|split;[exact B|rewrite Rminus_diag_eq,Rabs_R0 by reflexivity;lra]]. }
 assert(B:attention_relative*radius+attention_absolute+(2*radius)*(1/100000/(2-1/100000))+(24/10000)*radius<=62/10000*radius)
   by (unfold attention_relative,attention_absolute;lra).
 destruct gpt.
 - destruct(G eq_refl)as[N P];apply (gpt512_vs_perturbed_fused_bounded radius packet keys score score v (-33/2) (1/100000));try assumption;lia || lra.
 - apply(sdpa_perturbed_materialized_row_bounded radius keys score score v (-33/2) (1/100000));try assumption;lra.
Qed.

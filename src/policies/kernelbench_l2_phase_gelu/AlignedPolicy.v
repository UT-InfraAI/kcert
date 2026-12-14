(** The padded NHWC direct contractions gather the same real products as the
    stride-2 Model. The channel and tap nesting can change in the real sum. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding FloatingErfFunction
 PolicyOperations PolicyTransport PolicyActivations PolicySums PolicyChains.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics Tf32ConvExact WgmmaPhaseConv WgmmaPhaseWord.
From Kcert.Policies.kernelbench_l2_32 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_gelu_gemm Require Import ChainPolicy HardwareGelu.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Policies.kernelbench_l2_phase_activations Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_phase_gelu Require Import ChainPolicy.
Open Scope R_scope.

(** #36 uses the #16 tap identity but stores each width phase in a separate
    convolution. The width-0 phase has only one live tap. *)
Theorem l2pg36_aligned_terms : forall C h w (term:nat->nat->nat->R),
 (h<2)%nat -> (w<2)%nat ->
 policy_sum C (fun c=>policy_sum 3 (fun th=>if l2ph16_live h (2-th)%nat then
    policy_sum 3 (fun tw=>if l2ph16_live w (2-tw)%nat then term c (2-th)%nat (2-tw)%nat else 0)
    else 0)) =
 policy_sum (S h) (fun kh=>policy_sum (S w) (fun kw=>
    policy_sum C (fun c=>term c (l2ph16_tap h kh) (l2ph16_tap w kw)))).
Proof.
 intros C h w term H W;rewrite l2ph16_aligned_terms by assumption.
 apply policy_sum_ext;intros kh _;assert (w=0%nat \/ w=1%nat) as [E|E] by lia;subst w.
 - cbn [policy_sum Nat.leb];ring.
 - cbn [policy_sum Nat.leb];reflexivity.
Qed.

(** #93 stores a top and left zero border. Live output 2*q+r reads q+k
    in that padded layout and uses unpadded input q+k-1. *)
Lemma l2pg93_aligned_axis : forall q r i t:Z,
 (0<=r<2)%Z -> (0<=t<4)%Z ->
 ((2*i+t=2*q+r)%Z <-> (0<=i-q+1<=1 /\ t=2+r-2*(i-q+1))%Z).
Proof. intros;split;intros;lia. Qed.

Definition l2pg93_tap r k := ((2+r+2*k) mod 4)%nat.
Definition l2pg93_live r t := Nat.eqb (t mod 2) r.
Lemma l2pg93_axis_sum : forall r (f:nat->R), (r<2)%nat ->
 policy_sum 4 (fun t=>if l2pg93_live r (3-t)%nat then f (3-t)%nat else 0)=
 policy_sum 2 (fun k=>f (l2pg93_tap r k)).
Proof.
 intros r f R;assert (r=0%nat \/ r=1%nat) as [E|E] by lia;subst r.
 - change (0+0+f 2%nat+0+f 0%nat=0+f 2%nat+f 0%nat);ring.
 - change (0+f 3%nat+0+f 1%nat+0=0+f 3%nat+f 1%nat);ring.
Qed.

Theorem l2pg93_aligned_terms : forall C h w (term:nat->nat->nat->R),
 (h<2)%nat -> (w<2)%nat ->
 policy_sum C (fun c=>policy_sum 4 (fun th=>if l2pg93_live h (3-th)%nat then
    policy_sum 4 (fun tw=>if l2pg93_live w (3-tw)%nat then term c (3-th)%nat (3-tw)%nat else 0)
    else 0)) =
 policy_sum 2 (fun kh=>policy_sum 2 (fun kw=>
    policy_sum C (fun c=>term c (l2pg93_tap h kh) (l2pg93_tap w kw)))).
Proof.
 intros C h w term H W.
 transitivity (policy_sum C (fun c=>policy_sum 2 (fun kh=>policy_sum 2
  (fun kw=>term c (l2pg93_tap h kh) (l2pg93_tap w kw))))).
 - apply policy_sum_ext;intros c _.
   transitivity (policy_sum 2 (fun kh=>policy_sum 4 (fun tw=>
    if l2pg93_live w (3-tw)%nat then term c (l2pg93_tap h kh) (3-tw)%nat else 0))).
   + exact (l2pg93_axis_sum h (fun th=>policy_sum 4 (fun tw=>
       if l2pg93_live w (3-tw)%nat then term c th (3-tw)%nat else 0)) H).
   + apply policy_sum_ext;intros kh _;apply l2pg93_axis_sum;exact W.
 - rewrite policy_sum_swap;apply policy_sum_ext;intros kh _;apply policy_sum_swap.
Qed.

Definition l2pg_direct_bound s w x b c p :=
 tg_exact_factor (tg_terms s)*tg_magnitude s w x b c p+bpow radix2 (-60).

(** Each height row supplies its checked phase geometry and spatial index. Its
    exact products equal the corresponding Model scatter products by the
    axis and sum identities, with zero on the padded border. *)
Lemma l2pg36_reduction_error : forall H n (v:nat->nat->Z) (bias:nat->Z)
 (X E:nat->nat->R) Y beta,
 0<=beta ->
 (forall h c,(h<H)%nat -> (c<=n)%nat ->
  policy_finite (v h c) /\ Rabs (fp32_word_real (v h c)-X h c)<=E h c /\
  policy_finite (bias c) /\
  Rabs (fp32_word_real (v h c)+fp32_word_real (bias c))<=policy_overflow /\
  Rabs (fp32_word_real (policy_add (v h c) (bias c)))<=policy_overflow /\
  l2pg_bias_bound (v h c) (bias c) (E h c)<=beta) ->
 let real:=fun h=>policy_min_fold n (fun c=>X h c+fp32_word_real (bias c)) in
 (forall h,(h<H)%nat -> Rabs (real h)<=Y h) ->
 (1+fp32_u)^H*policy_sum H Y+(INR H+1)*(1+fp32_u)^H*beta<=policy_overflow ->
 let summed:=l2pg36_sum H (fun h=>l2pg36_minimum n (v h) bias) in
 policy_finite summed /\ Rabs (fp32_word_real summed-policy_sum H real)<=l2pg36_sum_bound H Y beta.
Proof.
 intros H n v bias X E Y beta B P real R Room summed.
 set (m:=fun h=>l2pg36_minimum n (v h) bias).
 assert (Min:forall h,(h<H)%nat ->
   policy_finite (m h) /\ Rabs (fp32_word_real (m h)-real h)<=beta).
 { intros h I.
   assert (Channel:forall c,(c<=n)%nat ->
     policy_finite (l2pg36_channel (v h c) (bias c)) /\
     Rabs (fp32_word_real (l2pg36_channel (v h c) (bias c))-(X h c+fp32_word_real (bias c)))<=beta).
   { intros c C;destruct (P h c I C) as (VF & VE & BF & A & Unit & Bound).
     destruct (policy_transport_add_word _ _ _ _ VF BF A VE) as [AF AE].
     destruct (policy_multiply_one _ AF Unit) as [F V].
     unfold l2pg36_channel;split;[exact F|rewrite V].
     unfold l2pg_bias_bound in Bound;lra. }
   unfold m,l2pg36_minimum,real.
   destruct (l2_min_fold_word_real n (fun c=>l2pg36_channel (v h c) (bias c))
     ltac:(intros c C;exact (proj1 (Channel c C)))) as [F V].
   split;[exact F|rewrite V;apply policy_transport_min_fold;intros c C;exact (proj2 (Channel c C))]. }
 assert (SumRoom:(1+fp32_u)^H*(1+0)*policy_sum H Y+
   (INR H+1)*(1+fp32_u)^H*beta<=policy_overflow)
   by (rewrite Rplus_0_r,Rmult_1_r;exact Room).
 destruct (policy_add_fold_error m real Y 0 beta H ltac:(lra) B
   ltac:(intros h I;exact (proj1 (Min h I))) R
   ltac:(intros h I;rewrite Rmult_0_l,Rplus_0_l;exact (proj2 (Min h I))) SumRoom) as [SF SE].
 rewrite Rplus_0_r,Rmult_1_r in SE.
 change (policy_finite summed) in SF.
 change (Rabs (fp32_word_real summed-policy_sum H real)<=l2pg36_sum_bound H Y beta) in SE.
 split;assumption.
Qed.

Theorem l2pg36_word_tail : forall H n (v:nat->nat->Z) (bias:nat->Z) extra
 (X E:nat->nat->R) Y beta,
 0<=beta ->
 (forall h c,(h<H)%nat -> (c<=n)%nat ->
  policy_finite (v h c) /\ Rabs (fp32_word_real (v h c)-X h c)<=E h c /\
  policy_finite (bias c) /\
  Rabs (fp32_word_real (v h c)+fp32_word_real (bias c))<=policy_overflow /\
  Rabs (fp32_word_real (policy_add (v h c) (bias c)))<=policy_overflow /\
  l2pg_bias_bound (v h c) (bias c) (E h c)<=beta) ->
 let real:=fun h=>policy_min_fold n (fun c=>X h c+fp32_word_real (bias c)) in
 (forall h,(h<H)%nat -> Rabs (real h)<=Y h) ->
 (1+fp32_u)^H*policy_sum H Y+(INR H+1)*(1+fp32_u)^H*beta<=policy_overflow ->
 let summed:=l2pg36_sum H (fun h=>l2pg36_minimum n (v h) bias) in
 policy_finite extra ->
 Rabs (fp32_word_real summed)<=bpow radix2 60 ->
 Rabs (fp32_word_real (l2_gelu_word summed)+fp32_word_real extra)<=policy_overflow ->
 policy_finite (l2pg36_word summed extra) /\
 Rabs (fp32_word_real (l2pg36_word summed extra)-
   (policy_gelu_erf (policy_sum H real)+fp32_word_real extra))<=
 l2pg36_bound summed extra (l2pg36_sum_bound H Y beta).
Proof.
 intros H n v bias extra X E Y beta B P real R Room summed EF Gelu Add.
 destruct (l2pg36_reduction_error H n v bias X E Y beta B P R Room) as [SF SE].
 change (policy_finite summed) in SF.
 change (Rabs (fp32_word_real summed-policy_sum H real)<=l2pg36_sum_bound H Y beta) in SE.
 destruct (l2_gelu_transport _ _ _ SF Gelu SE) as [GF GE].
 destruct (policy_transport_add_word _ _ _ _ GF EF Add GE) as [OF OE].
 unfold l2pg36_word,l2pg36_bound;split;[exact OF|lra].
Qed.

Theorem l2pg36_hw_word_tail : forall hw, fp32_hardware_documented hw -> forall H n (v:nat->nat->Z) (bias:nat->Z) extra
 (X E:nat->nat->R) Y beta,
 0<=beta ->
 (forall h c,(h<H)%nat -> (c<=n)%nat ->
  policy_finite (v h c) /\ Rabs (fp32_word_real (v h c)-X h c)<=E h c /\
  policy_finite (bias c) /\
  Rabs (fp32_word_real (v h c)+fp32_word_real (bias c))<=policy_overflow /\
  Rabs (fp32_word_real (policy_add (v h c) (bias c)))<=policy_overflow /\
  l2pg_bias_bound (v h c) (bias c) (E h c)<=beta) ->
 let real:=fun h=>policy_min_fold n (fun c=>X h c+fp32_word_real (bias c)) in
 (forall h,(h<H)%nat -> Rabs (real h)<=Y h) ->
 (1+fp32_u)^H*policy_sum H Y+(INR H+1)*(1+fp32_u)^H*beta<=policy_overflow ->
 let summed:=l2pg36_sum H (fun h=>l2pg36_minimum n (v h) bias) in
 policy_finite extra ->
 Rabs (fp32_word_real summed)<=bpow radix2 60 ->
 Rabs (fp32_word_real (l2_hw_gelu hw summed)+fp32_word_real extra)<=policy_overflow ->
 policy_finite (policy_add (l2_hw_gelu hw summed) extra) /\
 Rabs (fp32_word_real (policy_add (l2_hw_gelu hw summed) extra)-
   (policy_gelu_erf (policy_sum H real)+fp32_word_real extra))<=
 13/10*l2pg36_sum_bound H Y beta+l2_gelu_envelope true (fp32_word_real summed)+
 fp32_u*Rabs (fp32_word_real (l2_hw_gelu hw summed)+fp32_word_real extra).
Proof.
 intros hw Documented H n v bias extra X E Y beta B P real R Room summed EF Gelu Add.
 destruct (l2pg36_reduction_error H n v bias X E Y beta B P R Room) as [SF SE].
 change (policy_finite summed) in SF.
 change (Rabs (fp32_word_real summed-policy_sum H real)<=l2pg36_sum_bound H Y beta) in SE.
 destruct (l2_hw_gelu_transport hw Documented _ _ _ SF Gelu SE) as [GF GE].
 destruct (policy_transport_add_word _ _ _ _ GF EF Add GE) as [OF OE].
 split;[exact OF|lra].
Qed.

Theorem l2pg36_aligned_original : forall (d:nat->tg_shape) (w x:nat->nat->Z)
 b (pixel:nat->nat) H n (v:nat->nat->Z) (bias:nat->Z) extra (X:nat->nat->R) Y beta,
 0<=beta ->
 (forall h c,(h<H)%nat -> (c<=n)%nat ->
  (tg_terms (d h)<=4096)%nat /\ tc_words_valid (w h) /\ tc_words_valid (x h) /\
  tc_words_small (w h) /\ tc_words_small (x h) /\
  tc_output_related (tg_output_budget (d h) (w h) (x h) b c (pixel h))
                    (tg_source_chain (d h) (w h) (x h) b c (pixel h)) (v h c) /\
  tg_exact (d h) (w h) (x h) b c (pixel h)=X h c /\
  policy_finite (bias c) /\
  Rabs (fp32_word_real (v h c)+fp32_word_real (bias c))<=policy_overflow /\
  Rabs (fp32_word_real (policy_add (v h c) (bias c)))<=policy_overflow /\
  l2pg_bias_bound (v h c) (bias c) (l2pg_direct_bound (d h) (w h) (x h) b c (pixel h))<=beta) ->
 let real:=fun h=>policy_min_fold n (fun c=>X h c+fp32_word_real (bias c)) in
 (forall h,(h<H)%nat -> Rabs (real h)<=Y h) ->
 (1+fp32_u)^H*policy_sum H Y+(INR H+1)*(1+fp32_u)^H*beta<=policy_overflow ->
 let summed:=l2pg36_sum H (fun h=>l2pg36_minimum n (v h) bias) in
 policy_finite extra ->
 Rabs (fp32_word_real summed)<=bpow radix2 60 ->
 Rabs (fp32_word_real (l2_gelu_word summed)+fp32_word_real extra)<=policy_overflow ->
 policy_finite (l2pg36_word summed extra) /\
 Rabs (fp32_word_real (l2pg36_word summed extra)-
   (policy_gelu_erf (policy_sum H real)+fp32_word_real extra))<=
 l2pg36_bound summed extra (l2pg36_sum_bound H Y beta).
Proof.
 intros d w x b pixel H n v bias extra X Y beta B P real R Room summed EF Gelu Add.
 eapply (l2pg36_word_tail H n v bias extra X
   (fun h c=>l2pg_direct_bound (d h) (w h) (x h) b c (pixel h))); try eassumption.
 intros h c I C; destruct (P h c I C) as (K & WV & XV & WS & XS & Rel & <- & Rest).
 destruct (tg_published_exact _ _ _ _ _ _ _ K WV XV WS XS Rel) as [F Bound].
 exact (conj F (conj Bound Rest)).
Qed.

Theorem l2pg36_wgmma_original : forall ic oc hIn wIn wt x b ow H n (v:nat->nat->Z) (bias:nat->Z) extra
 Y beta,
 let X:=fun h c=>wpc_exact ic oc hIn wIn 3 3 1 1 wt x b c h ow in
 let E:=fun h c=>wpc_output_error ic oc hIn wIn 3 3 1 1 wt x b c h ow in
 0<=beta ->
 (forall h c,(h<H)%nat -> (c<=n)%nat ->
  wpc_phase_word ic oc hIn wIn 3 3 1 1 1 1 wt x b c h ow (v h c) /\
  policy_finite (bias c) /\
  Rabs (fp32_word_real (v h c)+fp32_word_real (bias c))<=policy_overflow /\
  Rabs (fp32_word_real (policy_add (v h c) (bias c)))<=policy_overflow /\
  l2pg_bias_bound (v h c) (bias c) (E h c)<=beta) ->
 let real:=fun h=>policy_min_fold n (fun c=>X h c+fp32_word_real (bias c)) in
 (forall h,(h<H)%nat -> Rabs (real h)<=Y h) ->
 (1+fp32_u)^H*policy_sum H Y+(INR H+1)*(1+fp32_u)^H*beta<=policy_overflow ->
 let summed:=l2pg36_sum H (fun h=>l2pg36_minimum n (v h) bias) in
 policy_finite extra ->
 Rabs (fp32_word_real summed)<=bpow radix2 60 ->
 Rabs (fp32_word_real (l2_gelu_word summed)+fp32_word_real extra)<=policy_overflow ->
 policy_finite (l2pg36_word summed extra) /\
 Rabs (fp32_word_real (l2pg36_word summed extra)-
   (policy_gelu_erf (policy_sum H real)+fp32_word_real extra))<=
 l2pg36_bound summed extra (l2pg36_sum_bound H Y beta).
Proof.
 intros ic oc hIn wIn wt x b ow H n v bias extra Y beta X E B Each.
 apply (l2pg36_word_tail H n v bias extra X E Y beta B).
 intros h c I C; destruct (Each h c I C) as [Stage Rest].
 destruct (wpc_phase_word_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Stage) as [F Bound].
 exact (conj F (conj Bound Rest)).
Qed.

Theorem l2pg36_wgmma_hw_original : forall hw, fp32_hardware_documented hw -> forall ic oc hIn wIn wt x b ow H n (v:nat->nat->Z) (bias:nat->Z) extra
 Y beta,
 let X:=fun h c=>wpc_exact ic oc hIn wIn 3 3 1 1 wt x b c h ow in
 let E:=fun h c=>wpc_output_error ic oc hIn wIn 3 3 1 1 wt x b c h ow in
 0<=beta ->
 (forall h c,(h<H)%nat -> (c<=n)%nat ->
  wpc_phase_word ic oc hIn wIn 3 3 1 1 1 1 wt x b c h ow (v h c) /\
  policy_finite (bias c) /\
  Rabs (fp32_word_real (v h c)+fp32_word_real (bias c))<=policy_overflow /\
  Rabs (fp32_word_real (policy_add (v h c) (bias c)))<=policy_overflow /\
  l2pg_bias_bound (v h c) (bias c) (E h c)<=beta) ->
 let real:=fun h=>policy_min_fold n (fun c=>X h c+fp32_word_real (bias c)) in
 (forall h,(h<H)%nat -> Rabs (real h)<=Y h) ->
 (1+fp32_u)^H*policy_sum H Y+(INR H+1)*(1+fp32_u)^H*beta<=policy_overflow ->
 let summed:=l2pg36_sum H (fun h=>l2pg36_minimum n (v h) bias) in
 policy_finite extra ->
 Rabs (fp32_word_real summed)<=bpow radix2 60 ->
 Rabs (fp32_word_real (l2_hw_gelu hw summed)+fp32_word_real extra)<=policy_overflow ->
 policy_finite (policy_add (l2_hw_gelu hw summed) extra) /\
 Rabs (fp32_word_real (policy_add (l2_hw_gelu hw summed) extra)-
   (policy_gelu_erf (policy_sum H real)+fp32_word_real extra))<=
 13/10*l2pg36_sum_bound H Y beta+l2_gelu_envelope true (fp32_word_real summed)+
 fp32_u*Rabs (fp32_word_real (l2_hw_gelu hw summed)+fp32_word_real extra).
Proof.
 intros hw Documented ic oc hIn wIn wt x b ow H n v bias extra Y beta X E B Each.
 apply (l2pg36_hw_word_tail hw Documented H n v bias extra X E Y beta B).
 intros h c I C; destruct (Each h c I C) as [Stage Rest].
 destruct (wpc_phase_word_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Stage) as [F Bound].
 exact (conj F (conj Bound Rest)).
Qed.

Theorem l2pg93_aligned_original : forall s w x b oc p v bias X,
 (tg_terms s<=4096)%nat -> tc_words_valid w -> tc_words_valid x ->
 tc_words_small w -> tc_words_small x ->
 tc_output_related (tg_output_budget s w x b oc p) (tg_source_chain s w x b oc p) v ->
 tg_exact s w x b oc p=X -> l2pg93_room v bias ->
 policy_finite (l2pg93_word v bias) /\
 Rabs (fp32_word_real (l2pg93_word v bias)-l2pg93_exact X bias)<=
 l2pg93_bound v bias (l2pg_direct_bound s w x b oc p).
Proof.
 intros s w x b oc p v bias X K WV XV WS XS Rel <- Room.
 destruct (tg_published_exact _ _ _ _ _ _ _ K WV XV WS XS Rel) as [F E].
 exact (l2pg93_tail _ _ _ _ F Room E).
Qed.

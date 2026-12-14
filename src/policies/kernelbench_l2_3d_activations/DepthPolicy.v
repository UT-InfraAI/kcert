(** Layout and Model equivalence for the #47 adjacent-depth NHWC row run. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Bool.Bool Lia Lra.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding PolicyOperations PolicySums.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics Tf32ConvExact.
From Kcert.Policies.kernelbench_l2_3d_activations Require Import ChainPolicy.
Open Scope R_scope.

(** A depth pair reads input depths 2*q through 2*q+3. Each output
    phase r uses the live slice from r through r+2. *)
Lemma l2v47_packed_depth : forall D q t,
 (q<(D-2)/2)%nat -> (t<4)%nat ->
 ((2*q+t) mod D=2*q+t)%nat.
Proof.
 intros D q t Q T;apply Nat.mod_small.
 pose proof (Nat.div_mod (D-2) 2 ltac:(lia));lia.
Qed.

Lemma l2v47_original_tap : forall r k,
 (r<2)%nat -> (k<3)%nat -> ((r+k+2*r) mod 3=k)%nat.
Proof.
 intros r k R K;replace (r+k+2*r)%nat with (k+r*3)%nat by ring.
 rewrite Nat.mod_add by lia;apply Nat.mod_small;exact K.
Qed.

Lemma l2v47_output_address : forall b q r c p pairs channels plane,
 (q<pairs)%nat -> (r<2)%nat -> (c<channels)%nat -> (p<plane)%nat ->
 ((((b*pairs+q)*(2*channels)+r*channels+c)*plane+p)=
  (((2*(b*pairs+q)+r)*channels+c)*plane+p))%nat.
Proof. intros;ring. Qed.

Definition l2v47_live_depth r t := Nat.leb r t && Nat.ltb t (r+3).
Definition l2v47_depth_tap r t := ((t+2*r) mod 3)%nat.

Lemma l2v47_depth_terms : forall r (f:nat->R),(r<2)%nat ->
 policy_sum 4 (fun t=>if l2v47_live_depth r t then f (l2v47_depth_tap r t) else 0)=
 policy_sum 3 f.
Proof.
 intros r f R;assert (r=0%nat \/ r=1%nat) as [E|E] by lia;subst r.
 - change (0+f 0%nat+f 1%nat+f 2%nat+0=0+f 0%nat+f 1%nat+f 2%nat);ring.
 - change (0+0+f 0%nat+f 1%nat+f 2%nat=0+f 0%nat+f 1%nat+f 2%nat);ring.
Qed.

(** The equality applies both to signed products and to their absolute
    masses. The packed order is height, width, packed depth, channel. *)
Theorem l2v47_depth_products : forall I r (term:nat->nat->nat->nat->R),
 (r<2)%nat ->
 policy_sum I (fun i=>policy_sum 3 (fun kd=>policy_sum 3 (fun kh=>policy_sum 3 (term i kd kh)))) =
 policy_sum 3 (fun kh=>policy_sum 3 (fun kw=>policy_sum 4 (fun t=>
  if l2v47_live_depth r t then policy_sum I (fun i=>term i (l2v47_depth_tap r t) kh kw) else 0))).
Proof.
 intros I r term R.
 assert (Reorder:policy_sum I (fun i=>policy_sum 3 (fun kd=>policy_sum 3 (fun kh=>policy_sum 3 (term i kd kh)))) =
   policy_sum 3 (fun kd=>policy_sum 3 (fun kh=>policy_sum 3 (fun kw=>policy_sum I (fun i=>term i kd kh kw))))).
 { rewrite policy_sum_swap;apply policy_sum_ext;intros kd _.
   rewrite policy_sum_swap;apply policy_sum_ext;intros kh _;apply policy_sum_swap. }
 rewrite Reorder,policy_sum_swap;apply policy_sum_ext;intros kh _.
 rewrite policy_sum_swap;apply policy_sum_ext;intros kw _.
 symmetry;exact (l2v47_depth_terms r (fun kd=>policy_sum I (fun i=>term i kd kh kw)) R).
Qed.

Theorem l2v47_depth_original : forall s w x b oc p c bias X,
 (tg_terms s<=4096)%nat -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 tc_output_related (tg_output_budget s w x b oc p) (tg_source_chain s w x b oc p) c ->
 tg_exact s w x b oc p=X -> l2v47_room c bias ->
 policy_finite (l2v47_word c bias) /\
 Rabs (fp32_word_real (l2v47_word c bias)-l2v47_real X bias)<=
 l2v47_bound c bias (l2v_conv_bound s w x b oc p).
Proof.
 intros s w x b oc p c bias X K WV XV WS XS Rel <- Room.
 destruct (tg_published_exact _ _ _ _ _ _ _ K WV XV WS XS Rel) as [F E].
 exact (l2v47_tail _ _ _ _ F Room E).
Qed.

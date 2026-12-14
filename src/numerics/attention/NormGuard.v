(** The integer score statistic used at deployment bounds the absolute
    product mass for every query/key pair. This also bounds every partial
    contraction without materializing a score matrix. *)
From Stdlib Require Import Reals.Reals ZArith.ZArith Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget.
From Kcert.Spec.numerics Require Import FloatingUnits FloatingExpInput FloatingApproxRounding
  PolicyOperations PolicySums PolicyChains PolicyNormalization.
From Kcert.Analyses.attention Require Import SdpaNormGuard.
Open Scope R_scope.

Lemma sdpa_norm_bin_real : forall w,sdpa_norm_wordb w=true -> policy_finite w ->
 Rabs(fp32_word_real w)<=IZR (sdpa_norm_bin w)/256.
Proof.
 intros w G [Valid Fin];destruct (finite_units_complete Binary32 w Valid Fin) as [u U].
 destruct (sdpa_norm_bin_upper w u G U) as [B H];apply IZR_le in H.
 destruct (finite_units_reference _ _ _ U) as [_ E].
 change (fp32_word_real w=IZR u*bpow radix2 (-149)) in E.
 rewrite E,Rabs_mult,<-abs_IZR,Rabs_pos_eq by (left;apply bpow_gt_0).
 rewrite mult_IZR in H.
 change (IZR (2^141)) with 2787593149816327892691964784081045188247552 in H.
 change (bpow radix2 (-149)) with (/713623846352979940529142984724747568191373312).
 lra.
Qed.

Lemma sdpa_norm_sum_real : forall d words total,
 (forall i,(i<d)%nat -> policy_finite(words i)) ->
 sdpa_norm_words d (fun i=>Some(words i))=Some total ->
 65536 * policy_sum d (fun i=>let x:=Rabs(fp32_word_real(words i)) in x*x)<=IZR total.
Proof.
 induction d as [|n IH];intros w total Fin Sum.
 - cbn in Sum;inversion Sum;cbn;lra.
 - cbn [sdpa_norm_words] in Sum;destruct (sdpa_norm_words n _) as [prior|] eqn:P;try discriminate.
   destruct (sdpa_norm_wordb(w n))eqn:G;try discriminate;inversion Sum;subst total;clear Sum.
   specialize(IH w prior ltac:(intros;apply Fin;lia) P).
   pose proof (sdpa_norm_bin_real (w n) G (Fin n ltac:(lia))) as X.
   pose proof (Rabs_pos(fp32_word_real(w n))) as Nonneg.
   pose proof (Rmult_le_compat _ _ _ _ Nonneg Nonneg X X) as Sq.
   cbn [policy_sum];rewrite plus_IZR,mult_IZR;nra.
Qed.

Theorem sdpa_norm_row_cauchy : forall d q k qc kc mass,
 (forall i,(i<d)%nat -> policy_finite(q i) /\ policy_finite(k i)) ->
 sdpa_norm_rowb d (fun i=>Some(q i)) qc=true ->
 sdpa_norm_rowb d (fun i=>Some(k i)) kc=true ->
 (0<=mass /\ qc*kc<=mass*mass)%Z ->
 policy_product_abs q k d<=IZR mass.
Proof.
 intros d q k qc kc mass Fin Q K [M Caps].
 unfold sdpa_norm_rowb in Q,K.
 destruct (sdpa_norm_words d (fun i=>Some(q i)))as[qt|]eqn:Qs;try discriminate.
 destruct (sdpa_norm_words d (fun i=>Some(k i)))as[kt|]eqn:Ks;try discriminate.
 apply Z.leb_le,IZR_le in Q,K;rewrite mult_IZR in Q,K.
 pose proof (sdpa_norm_sum_real d q qt ltac:(intros i I;exact(proj1(Fin i I))) Qs) as Qb.
 pose proof (sdpa_norm_sum_real d k kt ltac:(intros i I;exact(proj2(Fin i I))) Ks) as Kb.
 set(a:=fun i=>Rabs(fp32_word_real(q i))) in *;set(b:=fun i=>Rabs(fp32_word_real(k i))) in *.
 change (65536*policy_sum d (fun i=>a i*a i)<=IZR qt) in Qb.
 change (65536*policy_sum d (fun i=>b i*b i)<=IZR kt) in Kb.
 change (IZR qt<=IZR qc*65536) in Q;change (IZR kt<=IZR kc*65536) in K.
 pose proof (policy_sum_cauchy_schwarz d a b) as CS.
 pose proof (policy_sum_nonneg d (fun i=>a i*a i) ltac:(intros;nra)) as Q0.
 pose proof (policy_sum_nonneg d (fun i=>b i*b i) ltac:(intros;nra)) as K0.
 assert (QR:policy_sum d (fun i=>a i*a i)<=IZR qc) by lra.
 assert (KR:policy_sum d (fun i=>b i*b i)<=IZR kc) by lra.
 pose proof (Rmult_le_compat _ _ _ _ Q0 K0 QR KR) as P.
 apply IZR_le in M,Caps;rewrite !mult_IZR in Caps.
 assert (E:policy_product_abs q k d=policy_sum d (fun i=>a i*b i)).
 { apply policy_sum_ext;intros;unfold a,b;rewrite Rabs_mult;reflexivity. }
 rewrite E;nra.
Qed.

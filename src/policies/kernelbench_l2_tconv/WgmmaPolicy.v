(** Carry the selected volumetric phase word through the residual chain of #20. *)
From Stdlib Require Import ZArith Reals.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding PolicyOperations PolicyTransport.
From Kcert.Policies.kernelbench_l2_tconv Require Import ChainPolicy.
From Kcert.Analyses.numerics Require Import WgmmaVolumeWord.
Open Scope R_scope.

Lemma l2t_word20_error : forall c b0 bias X E,
 policy_finite c -> Rabs (fp32_word_real c-X)<=E ->
 policy_finite b0 -> policy_finite bias ->
 Rabs (fp32_word_real c+fp32_word_real b0)<=policy_overflow ->
 Rabs (fp32_word_real (l2t_o c b0)+fp32_word_real bias)<=policy_overflow ->
 Rabs (fp32_word_real (l2t_v1_20 c b0 bias)+fp32_word_real (l2t_o c b0))<=policy_overflow ->
 Rabs (fp32_word_real (l2t_v2_20 c b0 bias)*fp32_word_real (l2t_o c b0))<=policy_overflow ->
 Rabs (fp32_word_real (l2t_v3_20 c b0 bias)+fp32_word_real (l2t_o c b0))<=policy_overflow ->
 policy_finite (l2t_out20 c b0 bias) /\
 Rabs (fp32_word_real (l2t_out20 c b0 bias)-l2t_exact20 X (fp32_word_real b0) (fp32_word_real bias))<=
  l2t_bound20 E c b0 bias.
Proof.
 intros c b0 bias X E CF Conv B0 B1 R1 R2 R3 R4 R5.
 destruct (policy_transport_add_word c b0 _ _ CF B0 R1 Conv) as [OF O].
 fold (l2t_o c b0) in OF,O.
 destruct (policy_transport_add_word _ bias _ _ OF B1 R2 O) as [V1F V1].
 fold (l2t_v1_20 c b0 bias) in V1F,V1.
 destruct (policy_transport_add _ _ _ _ _ _ V1F OF R3 V1 O) as [V2F V2].
 fold (l2t_v2_20 c b0 bias) in V2F,V2.
 destruct (policy_transport_multiply _ _ _ _ _ _ V2F OF R4 V2 O) as [V3F V3].
 fold (l2t_v3_20 c b0 bias) in V3F,V3.
 destruct (policy_transport_add _ _ _ _ _ _ V3F OF R5 V3 O) as [V4F V4].
 split;[exact V4F|].
 unfold l2t_out20,l2t_exact20,l2t_bound20,l2t_E4_20,l2t_E3_20,l2t_E1;cbv zeta.
 unfold l2t_out20 in V4;exact V4.
Qed.

Theorem l2t20_wgmma_original : forall ic oc d h w b o wt x c b0 bias,
 let X:=wp3_exact ic oc d h w b o wt x in let E:=wp3_error ic oc d h w b o false wt x in
 wp3_phase_word ic oc d h w b o false wt x c ->
 policy_finite b0 -> policy_finite bias ->
 Rabs (fp32_word_real c+fp32_word_real b0)<=policy_overflow ->
 Rabs (fp32_word_real (l2t_o c b0)+fp32_word_real bias)<=policy_overflow ->
 Rabs (fp32_word_real (l2t_v1_20 c b0 bias)+fp32_word_real (l2t_o c b0))<=policy_overflow ->
 Rabs (fp32_word_real (l2t_v2_20 c b0 bias)*fp32_word_real (l2t_o c b0))<=policy_overflow ->
 Rabs (fp32_word_real (l2t_v3_20 c b0 bias)+fp32_word_real (l2t_o c b0))<=policy_overflow ->
 policy_finite (l2t_out20 c b0 bias) /\
 Rabs (fp32_word_real (l2t_out20 c b0 bias)-l2t_exact20 X (fp32_word_real b0) (fp32_word_real bias))<=
  l2t_bound20 E c b0 bias.
Proof.
 intros ic oc d h w b o wt x c b0 bias X E Stage.
 destruct (wp3_phase_word_bound _ _ _ _ _ _ _ _ _ _ _ Stage) as [F Close].
 exact (l2t_word20_error c b0 bias X E F Close).
Qed.

From Kcert.Analyses.numerics Require Import PhaseTailLayout.

(** #26 reads the external addend and writes the result at the logical
    NCDHW destination. The phase buffer itself uses the cropped address. *)
Theorem pt26_scatter : forall live size offset row read p u ic oc d h w b o ext wt x b0 addend,
  let i:=pt_logical live p u in let y:=pt_load live size offset row read p u in
  let logical:=pt_gather live size offset row read in
  let a:=addend (row*pt_volume (pt_double live)+i)%nat in
  let X:=wp3_exact ic oc d h w b o wt x in let E:=wp3_error ic oc d h w b o ext wt x in
  (p<8)%nat -> (u<pt_volume live)%nat -> wp3_phase_word ic oc d h w b o ext wt x (logical i) ->
  policy_finite b0 -> policy_finite a ->
  Rabs (fp32_word_real y+fp32_word_real b0)<=policy_overflow ->
  Rabs (fp32_word_real (l2t_o y b0)+fp32_word_real a)<=policy_overflow ->
  Rabs (fp32_word_real (l2t_v26 y b0 a)+3)<=policy_overflow ->
  Rabs (fp32_word_real (l2t_v26 y b0 a)*fp32_word_real (l2t_m26 y b0 a))<=policy_overflow ->
  Rabs (fp32_word_real (l2t_p26 y b0 a)/6)<=policy_overflow ->
  Rabs (fp32_word_real (l2t_v26 y b0 a)*fp32_word_real (l2t_h26 y b0 a))<=policy_overflow ->
  policy_finite (l2t_out26 y b0 a) /\
  Rabs (fp32_word_real (l2t_out26 y b0 a)-l2t_exact26 X (fp32_word_real b0) (fp32_word_real a))<=
    l2t_bound26 E y b0 a.
Proof.
  intros live size offset row read p u ic oc d h w b o ext wt x b0 addend i y logical a X E P U Stage.
  assert (Y:y=logical i) by (apply pt_load_gather; assumption).
  rewrite <-Y in Stage. destruct (wp3_phase_word_bound _ _ _ _ _ _ _ _ _ _ _ Stage) as [F Bound].
  exact (l2t_word26_error X E y b0 a F Bound).
Qed.

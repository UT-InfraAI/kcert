(** * Rounding analysis of the declared error function.
    A generic FP32 Horner envelope, the small path [fma(p(RN(x*x)), x, x)]
    for [|x| < 1] and the large path [RN(1 + N(|x| - 2.5))] for
    [1 <= |x| < 4]. Every arithmetic site of both paths gives a finite,
    non-NaN result, so every per-site arithmetic choice gives the reference
    result. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals QArith.QArith QArith.Qabs Reals.Qreals Lists.List Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingResult FloatingScalarChoices FloatingChoicePatch
 FloatingApproxSoftware FloatingErfSoftware FloatingPositiveBits FloatingExpExpansionTrace.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingUnits FloatingRounding FloatingComputeBridge
 FloatingExpInput FloatingExpApproximation FloatingApproxRounding FloatingExpApproxBound FloatingLogBound
 FloatingPolynomialCheck FloatingErfFunction FloatingErfCertificate FloatingErfApproximation.
Import ListNotations.
Open Scope R_scope.
Local Notation fp32_finite w := (reference_finite Binary32 (reference_from_bits Binary32 w)=true).

(** ** A generic Horner envelope. The coefficients after the leading one are
    listed highest degree first. *)
Ltac q2r_in H := repeat first [rewrite Q2R_Qred in H|rewrite Q2R_erf_qpow_div_fact in H|rewrite Q2R_minus in H
 |rewrite Q2R_plus in H|rewrite Q2R_mult in H|rewrite Q2R_opp in H|rewrite Qabs_Rabs in H].
Fixpoint erf_horner_words (choices:fp32_arithmetic_choices) (sites:list nat) (lead:Z) (rest:list Z) (x:Z) : Z :=
 match rest,sites with
 | c::rs,site::ss=>erf_horner_words choices ss (fp32_choice_fma choices site lead x c) rs x
 | _,_=>lead end.
Fixpoint erf_horner_real (lead:R) (rest:list R) (x:R) : R :=
 match rest with []=>lead | c::rs=>erf_horner_real (lead*x+c) rs x end.
Fixpoint erf_horner_error (err bound rho:R) (rest:list R) : R :=
 match rest with []=>err | c::rs=>
  erf_horner_error (fp32_u*(bound*rho+Rabs c+err*rho)+bpow radix2 (-150)%Z+err*rho) (bound*rho+Rabs c) rho rs end.
Fixpoint erf_horner_headroom (err bound rho:R) (rest:list R) : Prop :=
 match rest with []=>True | c::rs=>
  bound*rho+Rabs c+err*rho<=2 /\
  erf_horner_headroom (fp32_u*(bound*rho+Rabs c+err*rho)+bpow radix2 (-150)%Z+err*rho) (bound*rho+Rabs c) rho rs end.
Theorem erf_horner_sound : forall rest sites lead x exact err bound rho,
 length sites=length rest ->
 Forall (fun c=>floating_raw_valid Binary32 c /\ fp32_finite c) rest ->
 floating_raw_valid Binary32 lead -> fp32_finite lead ->
 floating_raw_valid Binary32 x -> fp32_finite x -> Rabs (fp32_word_real x)<=rho ->
 Rabs (fp32_word_real lead-exact)<=err -> Rabs exact<=bound ->
 erf_horner_headroom err bound rho (map fp32_word_real rest) ->
 exists result,(forall choices,erf_horner_words choices sites lead rest x=result) /\
 floating_raw_valid Binary32 result /\ fp32_finite result /\
 Rabs (fp32_word_real result-erf_horner_real exact (map fp32_word_real rest) (fp32_word_real x))<=
  erf_horner_error err bound rho (map fp32_word_real rest).
Proof.
 induction rest as [|c rest IH];intros sites lead x exact err bound rho Length Coefficients LV LF XV XF Rho Error Bound Headroom.
 - exists lead;split;[intros choices;destruct sites;reflexivity|].
   cbn [map erf_horner_real erf_horner_error];auto.
 - destruct sites as [|site sites];[discriminate|].
   cbn [length] in Length;injection Length as Length.
   inversion Coefficients as [|? ? [CV CF] Rest];subst.
   cbn [map erf_horner_headroom] in Headroom;destruct Headroom as [Room Headroom].
   destruct (floating_compute_fma_total Binary32 NearestEven lead x c LV XV CV) as [next Computed].
   assert (Linear:Rabs (exact*fp32_word_real x+fp32_word_real c)<=bound*Rabs (fp32_word_real x)*1+Rabs (fp32_word_real c)).
   { rewrite Rmult_1_r;apply expa_linear_bound;[exact Bound|apply Rle_refl]. }
   assert (RhoPos:0<=rho) by (pose proof (Rabs_pos (fp32_word_real x));lra).
   assert (BoundPos:0<=bound) by (pose proof (Rabs_pos exact);lra).
   assert (LinearRho:Rabs (exact*fp32_word_real x+fp32_word_real c)<=bound*rho+Rabs (fp32_word_real c)).
   { eapply Rle_trans;[exact Linear|];rewrite Rmult_1_r;apply Rplus_le_compat_r,Rmult_le_compat_l;assumption. }
   destruct (expa_horner_step lead x c next exact err (bound*rho+Rabs (fp32_word_real c)) rho LF XF CF Rho Error
    LinearRho Room Computed) as [NF Step].
   assert (NV:floating_raw_valid Binary32 next) by (eapply floating_compute_fma_valid;exact Computed).
   assert (BoundNext:Rabs (exact*fp32_word_real x+fp32_word_real c)<=bound*rho+Rabs (fp32_word_real c)) by exact LinearRho.
   destruct (IH sites next x (exact*fp32_word_real x+fp32_word_real c)
    (fp32_u*(bound*rho+Rabs (fp32_word_real c)+err*rho)+bpow radix2 (-150)%Z+err*rho)
    (bound*rho+Rabs (fp32_word_real c)) rho Length Rest NV NF XV XF Rho Step BoundNext Headroom)
    as [result [Same [RV [RF Accuracy]]]].
   exists result;split;[|split;[exact RV|split;[exact RF|exact Accuracy]]].
   intros choices;cbn [erf_horner_words].
   rewrite (fp32_choice_fma_non_nan_exact choices site lead x c next LV XV CV Computed
    ltac:(apply expa_finite_not_nan;assumption)).
   apply Same.
Qed.
(** The exact Horner value is the polynomial with the reversed coefficients. *)
Lemma erf_horner_real_eval : forall rest lead x,
 erf_horner_real (Q2R lead) (map Q2R rest) x=qpoly_eval (rev rest++[lead]) x.
Proof.
 assert (General:forall rest L x,erf_horner_real L (map Q2R rest) x=L*x^(length rest)+qpoly_eval (rev rest) x).
 { induction rest as [|c rest IH];intros L x;cbn [map erf_horner_real length pow rev].
   - cbn [qpoly_eval];ring.
   - rewrite IH,qpoly_eval_app,length_rev;cbn [pow];ring. }
 intros rest lead x;rewrite General,qpoly_eval_app,length_rev;ring.
Qed.
(** Rational evaluation of the envelope. *)
Definition erf_u_q : Q := 1#16777216.
Definition erf_tau_q : Q := 1#1427247692705959881058285969449495136382746624.
Fixpoint erf_horner_qerror (err bound rho:Q) (rest:list Q) : Q :=
 match rest with []=>err | c::rs=>
  erf_horner_qerror (Qred (erf_u_q*(bound*rho+Qabs c+err*rho)+erf_tau_q+err*rho)) (Qred (bound*rho+Qabs c)) rho rs end.
Fixpoint erf_horner_qheadroom (err bound rho:Q) (rest:list Q) : bool :=
 match rest with []=>true | c::rs=>
  Qle_bool (bound*rho+Qabs c+err*rho) 2 &&
  erf_horner_qheadroom (Qred (erf_u_q*(bound*rho+Qabs c+err*rho)+erf_tau_q+err*rho)) (Qred (bound*rho+Qabs c)) rho rs end.
Lemma erf_u_value : fp32_u=Q2R erf_u_q.
Proof. rewrite fp32_u_value;unfold Q2R;cbn;field. Qed.
Lemma erf_tau_value : bpow radix2 (-150)%Z=Q2R erf_tau_q.
Proof. rewrite fp32_tiny_value;unfold Q2R;cbn;field. Qed.
Theorem erf_horner_qerror_value : forall rest err bound rho,
 erf_horner_error (Q2R err) (Q2R bound) (Q2R rho) (map Q2R rest)=Q2R (erf_horner_qerror err bound rho rest).
Proof.
 induction rest as [|c rest IH];intros err bound rho;cbn [map erf_horner_error erf_horner_qerror];[reflexivity|].
 rewrite <-IH;f_equal;q2r;rewrite ?erf_u_value,?erf_tau_value;reflexivity.
Qed.
Theorem erf_horner_qheadroom_sound : forall rest err bound rho,
 erf_horner_qheadroom err bound rho rest=true -> erf_horner_headroom (Q2R err) (Q2R bound) (Q2R rho) (map Q2R rest).
Proof.
 induction rest as [|c rest IH];intros err bound rho Check;cbn [map erf_horner_headroom erf_horner_qheadroom] in *;[exact I|].
 apply andb_prop in Check as [Room Rest];split.
 - apply Qle_bool_imp_le,Qle_Rle in Room;q2r_in Room;replace (Q2R 2) with 2 in Room by (unfold Q2R;cbn;field).
   lra.
 - specialize (IH _ _ _ Rest);q2r_in IH;rewrite erf_u_value,erf_tau_value;exact IH.
Qed.
(** A polynomial is Lipschitz on [[-h, h]] with the magnitude of its derivative. *)
Theorem erf_qpoly_lipschitz : forall p h a b,0<=Q2R h -> Rabs a<=Q2R h -> Rabs b<=Q2R h ->
 Rabs (qpoly_eval p a-qpoly_eval p b)<=Q2R (qpoly_qmagnitude (qpoly_deriv p) h)*Rabs (a-b).
Proof.
 intros p h a b H A B.
 destruct (MVT_abs (qpoly_eval p) (qpoly_eval (qpoly_deriv p)) b a) as [c [Equal Between]];
  [intros;apply qpoly_eval_derivative|].
 rewrite Equal;apply Rmult_le_compat_r;[apply Rabs_pos|].
 apply qpoly_qmagnitude_bound;[exact H|].
 apply Rabs_le;apply Rabs_le_inv in A,B;unfold Rmin,Rmax in Between;destruct (Rle_dec b a);lra.
Qed.

(** ** Exact values of the graph constants. *)
Ltac erf_word_value :=
 unfold Q2R;cbn [Qnum Qden];unfold fp32_word_real;rewrite <-compute_decode_real;cbn -[IZR];unfold F2R;cbn [Fnum Fexp];
 cbn -[IZR];field.
Definition erf_small_lead : Z := 950318361.
Definition erf_small_words : list Z := [3125934976;1000997593;3168533639;1038554748;3200291743;1040414164]%Z.
Definition erf_small_sites : list nat := [10;12;14;16;18;20]%nat.
Definition erf_small_qlead : Q := 10794265#137438953472.
Definition erf_small_qwords : list Q :=
 [(-107511#134217728)%Q;(11141849#2147483648)%Q;(-14417031#536870912)%Q;(3786143#33554432)%Q;
  (-12620703#33554432)%Q;(2153845#16777216)%Q].
Lemma erf_small_poly_horner : forall choices s,
 fp32_erf_small_poly choices s=erf_horner_words choices erf_small_sites erf_small_lead erf_small_words s.
Proof. reflexivity. Qed.
Lemma erf_small_lead_value : fp32_word_real erf_small_lead=Q2R erf_small_qlead.
Proof. unfold erf_small_lead,erf_small_qlead;erf_word_value. Qed.
Lemma erf_small_words_value : map fp32_word_real erf_small_words=map Q2R erf_small_qwords.
Proof. cbn [map erf_small_words erf_small_qwords];repeat (apply f_equal2;[erf_word_value|]);reflexivity. Qed.
Lemma erf_small_coefficients_reversed : rev erf_small_qwords++[erf_small_qlead]=erf_small_coefficients.
Proof. reflexivity. Qed.
Lemma erf_small_words_finite : Forall (fun c=>floating_raw_valid Binary32 c /\ fp32_finite c) erf_small_words.
Proof. repeat constructor;try (apply fp32_constant_valid;lia);apply logk_constant_finite;lia. Qed.
Definition erf_large_lead : Z := 896568829.
Definition erf_large_words : list Z :=
 [889764116;3078899076;932467515;950691920;3113075769;965182643;974311751;3140965306;1002975372;
  3154986539;1007211938;3149033891;990822388;3117767756]%Z.
Definition erf_large_sites : list nat := [27;29;31;33;35;37;39;41;43;45;47;49;51;53]%nat.
Definition erf_large_qlead : Q := 15764989#17592186044416.
Definition erf_large_qwords : list Q :=
 [(2240069#4398046511104)%Q;(-2167137#137438953472)%Q;(9720635#549755813888)%Q;(697989#8589934592)%Q;
  (-9290809#34359738368)%Q;(8881331#34359738368)%Q;(9621831#17179869184)%Q;(-6007261#2147483648)%Q;
  (3279907#536870912)%Q;(-9258539#1073741824)%Q;(4483793#536870912)%Q;(-11694499#2147483648)%Q;
  (2338813#1073741824)%Q;(-3495699#8589934592)%Q].
Lemma erf_large_poly_horner : forall choices v,
 fp32_erf_large_poly choices v=erf_horner_words choices erf_large_sites erf_large_lead erf_large_words v.
Proof. reflexivity. Qed.
Lemma erf_large_lead_value : fp32_word_real erf_large_lead=Q2R erf_large_qlead.
Proof. unfold erf_large_lead,erf_large_qlead;erf_word_value. Qed.
Lemma erf_large_words_value : map fp32_word_real erf_large_words=map Q2R erf_large_qwords.
Proof. cbn [map erf_large_words erf_large_qwords];repeat (apply f_equal2;[erf_word_value|]);reflexivity. Qed.
Lemma erf_large_coefficients_reversed : rev erf_large_qwords++[erf_large_qlead]=erf_large_negated.
Proof. reflexivity. Qed.
Lemma erf_large_words_finite : Forall (fun c=>floating_raw_valid Binary32 c /\ fp32_finite c) erf_large_words.
Proof. repeat constructor;try (apply fp32_constant_valid;lia);apply logk_constant_finite;lia. Qed.

(** ** Envelopes of the two Horner chains. *)
Definition erf_small_rho : Q := 8388609#8388608.
Definition erf_large_rho : Q := 3#2.
Lemma erf_horner_constants :
 erf_horner_qheadroom 0 (Qabs erf_small_qlead) erf_small_rho erf_small_qwords=true /\
 Qle_bool (erf_horner_qerror 0 (Qabs erf_small_qlead) erf_small_rho erf_small_qwords) (1358#16777216000)=true /\
 Qle_bool (qpoly_qmagnitude (qpoly_deriv erf_small_coefficients) erf_small_rho) (7076#10000)=true /\
 erf_horner_qheadroom 0 (Qabs erf_large_qlead) erf_large_rho erf_large_qwords=true /\
 Qle_bool (erf_horner_qerror 0 (Qabs erf_large_qlead) erf_large_rho erf_large_qwords) (1218#16777216000)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem erf_small_horner : forall square,
 floating_raw_valid Binary32 square -> fp32_finite square -> Rabs (fp32_word_real square)<=8388609/8388608 ->
 exists polynomial,(forall choices,fp32_erf_small_poly choices square=polynomial) /\
 floating_raw_valid Binary32 polynomial /\ fp32_finite polynomial /\
 Rabs (fp32_word_real polynomial-qpoly_eval erf_small_coefficients (fp32_word_real square))<=1358/1000*fp32_u.
Proof.
 intros square SV SF Rho.
 destruct erf_horner_constants as [Room [Error _]].
 apply erf_horner_qheadroom_sound in Room.
 rewrite Q2R_zero,<-erf_small_words_value in Room.
 assert (Lead:Rabs (fp32_word_real erf_small_lead-Q2R erf_small_qlead)<=0) by (rewrite erf_small_lead_value,Rminus_diag,Rabs_R0;lra).
 assert (LeadBound:Rabs (Q2R erf_small_qlead)<=Q2R (Qabs erf_small_qlead)) by (rewrite Qabs_Rabs;lra).
 assert (RhoQ:Rabs (fp32_word_real square)<=Q2R erf_small_rho) by (unfold erf_small_rho,Q2R;cbn [Qnum Qden];lra).
 destruct (erf_horner_sound erf_small_words erf_small_sites erf_small_lead square (Q2R erf_small_qlead) 0
  (Q2R (Qabs erf_small_qlead)) (Q2R erf_small_rho) eq_refl erf_small_words_finite
  ltac:(apply fp32_constant_valid;unfold erf_small_lead,erf_large_lead;lia) ltac:(apply logk_constant_finite;unfold erf_small_lead,erf_large_lead;lia) SV SF RhoQ Lead LeadBound Room)
  as [polynomial [Same [PV [PF Accuracy]]]].
 exists polynomial;split;[intros choices;rewrite erf_small_poly_horner;apply Same|split;[exact PV|split;[exact PF|]]].
 rewrite erf_small_words_value,erf_horner_real_eval,erf_small_coefficients_reversed in Accuracy.
 rewrite <-Q2R_zero,erf_horner_qerror_value in Accuracy.
 apply Qle_bool_imp_le,Qle_Rle in Error.
 replace (Q2R (1358#16777216000)) with (1358/1000*fp32_u) in Error by (rewrite fp32_u_value;unfold Q2R;cbn;field).
 lra.
Qed.
Theorem erf_large_horner : forall shifted,
 floating_raw_valid Binary32 shifted -> fp32_finite shifted -> Rabs (fp32_word_real shifted)<=3/2 ->
 exists polynomial,(forall choices,fp32_erf_large_poly choices shifted=polynomial) /\
 floating_raw_valid Binary32 polynomial /\ fp32_finite polynomial /\
 Rabs (fp32_word_real polynomial-qpoly_eval erf_large_negated (fp32_word_real shifted))<=1218/1000*fp32_u.
Proof.
 intros shifted SV SF Rho.
 destruct erf_horner_constants as [_ [_ [_ [Room Error]]]].
 apply erf_horner_qheadroom_sound in Room.
 rewrite Q2R_zero,<-erf_large_words_value in Room.
 assert (Lead:Rabs (fp32_word_real erf_large_lead-Q2R erf_large_qlead)<=0) by (rewrite erf_large_lead_value,Rminus_diag,Rabs_R0;lra).
 assert (LeadBound:Rabs (Q2R erf_large_qlead)<=Q2R (Qabs erf_large_qlead)) by (rewrite Qabs_Rabs;lra).
 assert (RhoQ:Rabs (fp32_word_real shifted)<=Q2R erf_large_rho) by (unfold erf_large_rho,Q2R;cbn [Qnum Qden];lra).
 destruct (erf_horner_sound erf_large_words erf_large_sites erf_large_lead shifted (Q2R erf_large_qlead) 0
  (Q2R (Qabs erf_large_qlead)) (Q2R erf_large_rho) eq_refl erf_large_words_finite
  ltac:(apply fp32_constant_valid;unfold erf_small_lead,erf_large_lead;lia) ltac:(apply logk_constant_finite;unfold erf_small_lead,erf_large_lead;lia) SV SF RhoQ Lead LeadBound Room)
  as [polynomial [Same [PV [PF Accuracy]]]].
 exists polynomial;split;[intros choices;rewrite erf_large_poly_horner;apply Same|split;[exact PV|split;[exact PF|]]].
 rewrite erf_large_words_value,erf_horner_real_eval,erf_large_coefficients_reversed in Accuracy.
 rewrite <-Q2R_zero,erf_horner_qerror_value in Accuracy.
 apply Qle_bool_imp_le,Qle_Rle in Error.
 replace (Q2R (1218#16777216000)) with (1218/1000*fp32_u) in Error by (rewrite fp32_u_value;unfold Q2R;cbn;field).
 lra.
Qed.

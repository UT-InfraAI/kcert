(** The store-fold certificate yields the existing package endpoints. The
    source compares and selects raw words; the numerical package extrema
    use real comparisons on finite words. In particular both keep the
    first word at a signed-zero tie. *)
From Stdlib Require Import ZArith.ZArith Lists.List Reals.Reals Floats.SpecFloat Lia Lra.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions FloatingCompute.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingComputeBridge FloatingArithmetic
  FloatingExpInput FloatingApproxRounding PolicyOperations PolicySelection PolicyChains.
From Kcert.Analyses.numerics Require Import WgmmaPhaseConv WgmmaFoldTrace WgmmaFoldOrders.
From Kcert.Policies.kernelbench_l2_conv_epilogue Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_32 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_25_87 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_8 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_lse_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_activation_conv Require Import ChainPolicy.
Open Scope nat_scope.

Lemma wfold_min_start : forall x, policy_finite x -> wfold_min wfold_pos_inf x=x.
Proof.
  intros x F. unfold wfold_min.
  assert (Self : policy_compare FloatOrderedLessEqual wfold_pos_inf wfold_pos_inf=true) by reflexivity.
  rewrite Self. unfold policy_compare,floating_compute_compare.
  rewrite (proj2 (floating_raw_validb_spec _ _) (proj1 F)).
  change (floating_raw_validb Binary32 wfold_pos_inf) with true.
  change (floating_compute_decode Binary32 wfold_pos_inf) with (S754_infinity false).
  destruct (policy_decode_finite x F) as [[s ->]|[s [m [e ->]]]]; reflexivity.
Qed.

Lemma wfold_extrema_finite : forall a x, policy_finite a -> policy_finite x ->
  wfold_min a x=l2_min_word a x /\ wfold_max a x=l2_max_word a x.
Proof.
  intros a x A X. unfold wfold_min,wfold_max,l2_min_word,l2_max_word.
  assert (Self : forall q, policy_finite q -> policy_compare FloatOrderedLessEqual q q=true)
    by (intros; apply policy_less_equal_real; auto; lra).
  rewrite (Self a A),(Self x X). split.
  - destruct (policy_compare FloatOrderedLessEqual a x) eqn:C;
      destruct (Rle_dec _ _); try reflexivity;
      pose proof (policy_less_equal_real a x A X); intuition congruence.
  - destruct (policy_compare FloatOrderedLessEqual x a) eqn:C;
      destruct (Rle_dec _ _); try reflexivity;
      pose proof (policy_less_equal_real x a X A); intuition congruence.
Qed.

Lemma wfold_min_package : forall n f, (forall k,k<=n -> policy_finite (f k)) ->
  wfold_indexed (fun k acc => wfold_min acc (f k)) wfold_pos_inf (S n)=l2_min_fold_word n f.
Proof.
  induction n; intros f F; [apply wfold_min_start,F; lia|].
  change (wfold_min (wfold_indexed (fun k acc => wfold_min acc (f k)) wfold_pos_inf (S n)) (f (S n))=
          l2_min_word (l2_min_fold_word n f) (f (S n))).
  rewrite IHn by (intros; apply F; lia). apply wfold_extrema_finite.
  - apply l2_min_fold_word_real. intros. apply F. lia.
  - apply F. lia.
Qed.

Lemma wfold_indexed_ext : forall A (f g : nat -> A -> A) seed count,
  (forall k acc,k<count -> f k acc=g k acc) ->
  wfold_indexed f seed count=wfold_indexed g seed count.
Proof.
  intros A f g seed count. induction count; intros E; [reflexivity|].
  cbn [wfold_indexed]. rewrite E by lia. rewrite IHcount by (intros; apply E; lia).
  reflexivity.
Qed.

Theorem wfold_channel_exact : forall n plane b p bias scale y chunks carries out,
  p<plane ->
  let cword := fun k => y (wfold_channel_site (S n) plane b p k) in
  let lane := fun k => policy_multiply (policy_add (cword k) (bias k)) scale in
  (forall k,k<=n -> policy_finite (lane k)) ->
  wfold_channel_check (S n) plane b p bias scale y chunks carries out=true ->
  out=l2_min_fold_word n lane.
Proof.
  intros n plane b p bias scale y chunks carries out P cword lane F Check.
  apply wfold_checked_order in Check. rewrite Check, <- wfold_min_package by exact F.
  assert (Same : forall k, k<S n ->
    ((wfold_channel_site (S n) plane b p k / plane) mod S n)=k).
  { intros k K. unfold wfold_channel_site.
    rewrite (proj1 (wpc_divmod _ _ _ P)). apply (proj2 (wpc_divmod b (S n) k K)). }
  apply wfold_indexed_ext. intros k acc K.
  change (wfold_min acc (policy_multiply (policy_add (cword k)
    (bias ((wfold_channel_site (S n) plane b p k/plane) mod S n))) scale)=wfold_min acc (lane k)).
  rewrite (Same k K). reflexivity.
Qed.

(** #25 retains the explicit multiply by +1 from the shared minimum
    source. Real equality alone would lose the sign of a zero word. *)
Lemma wfold_times_one : forall x, policy_finite x ->
  policy_multiply x policy_one=x.
Proof.
  intros x F. destruct policy_one_finite as [One Value].
  pose proof (policy_binary_some ComputeMultiply x policy_one F One) as Compute.
  rewrite (floating_compute_binary_reference Binary32 NearestEven FloatingMultiply) in Compute.
  apply floating_binary_decoded in Compute.
  set (a:=reference_from_bits Binary32 x). set (one:=reference_from_bits Binary32 policy_one).
  assert (Head : reference_below_overflow Binary32 NearestEven (reference_real Binary32 a*reference_real Binary32 one)=true).
  { unfold reference_below_overflow. apply Rlt_bool_true.
    change (Rabs (fp32_round (fp32_word_real x*fp32_word_real policy_one))<bpow radix2 128)%R.
    rewrite Value,Rmult_1_r,policy_round_format by apply policy_word_format.
    apply (Binary.abs_B2R_lt_emax _ _ (reference_from_bits Binary32 x)). }
  destruct (reference_multiply_finite Binary32 NearestEven a one (proj2 F) (proj2 One) Head)
    as [Rounded Fin]. fold policy_multiply a one in Compute.
  assert (Product : policy_finite (policy_multiply x policy_one)).
  { split; [apply policy_binary_valid; assumption|]. unfold reference_finite in Fin |- *.
    rewrite Compute. exact Fin. }
  assert (Real : fp32_word_real (policy_multiply x policy_one)=fp32_word_real x).
  { unfold fp32_word_real at 1. rewrite Compute,Rounded.
    change (fp32_round (fp32_word_real x*fp32_word_real policy_one)=fp32_word_real x).
    rewrite Value,Rmult_1_r. apply policy_round_format, policy_word_format. }
  pose proof (Binary.Bmult_correct _ _ (reference_precision_positive Binary32)
    (reference_precision_bounded Binary32) (fun _ _ => reference_nan Binary32)
    (reference_mode NearestEven) a one) as Mult.
  unfold reference_below_overflow,reference_round,reference_real in Head. rewrite Head in Mult.
  destruct Mult as [_ [_ Sign]]. fold policy_multiply a one in Compute.
  enough (Eq:reference_from_bits Binary32 (policy_multiply x policy_one)=a).
  { apply (f_equal (reference_to_bits Binary32)) in Eq. unfold a in Eq.
    now rewrite !reference_bits_roundtrip in Eq by (apply Product || apply F). }
  apply Binary.B2R_Bsign_inj; [exact (proj2 Product)|exact (proj2 F)|exact Real|].
  rewrite Compute. unfold reference_binary. rewrite Sign.
  - change (Binary.Bsign _ _ one) with false. apply Bool.xorb_false_r.
  - fold (reference_binary Binary32 NearestEven FloatingMultiply a one). rewrite <-Compute.
    destruct Product as [_ PF]. unfold reference_finite in PF.
    destruct (reference_from_bits Binary32 (policy_multiply x policy_one)); discriminate || reflexivity.
Qed.

Lemma wfold_min_ext : forall n f g, (forall k,k<=n -> f k=g k) ->
  l2_min_fold_word n f=l2_min_fold_word n g.
Proof.
  induction n; intros f g E; cbn [l2_min_fold_word]; [apply E; lia|].
  rewrite (IHn f g) by (intros; apply E; lia). rewrite E by lia. reflexivity.
Qed.

Theorem wfold25_exact : forall n plane b p bias y chunks carries out,
  p<plane ->
  let cword := fun k => y (wfold_channel_site (S n) plane b p k) in
  (forall k, k<=n -> policy_finite (policy_add (cword k) (bias k))) ->
  wfold_channel_check (S n) plane b p bias policy_one y chunks carries out=true ->
  l225_double_tanh out=l225_word n cword bias.
Proof.
  intros n plane b p bias y chunks carries out P cword F Check.
  assert (Unit : forall k,k<=n -> policy_multiply (policy_add (cword k) (bias k)) policy_one=
    policy_add (cword k) (bias k)) by (intros k K; apply wfold_times_one; apply (F k K)).
  pose proof (wfold_channel_exact n plane b p bias policy_one y chunks carries out P) as Exact.
  cbv zeta in Exact. fold cword in Exact.
  rewrite (Exact ltac:(intros k K; change (policy_finite (policy_multiply (policy_add (cword k) (bias k)) policy_one)); rewrite (Unit k K); apply (F k K)) Check).
  unfold l225_word. f_equal. apply wfold_min_ext, Unit.
Qed.

Corollary wfold32_exact : forall n plane b p bias y chunks carries out,
  p<plane ->
  let cword := fun k => y (wfold_channel_site (S n) plane b p k) in
  (forall k, k<=n -> policy_finite (l2_scaled32 (cword k) (bias k))) ->
  wfold_channel_check (S n) plane b p bias l2_two y chunks carries out=true ->
  out=l2_min_fold_word n (fun k => l2_scaled32 (cword k) (bias k)).
Proof. intros. eapply wfold_channel_exact; eassumption. Qed.

Lemma wfold_max_start : forall x, policy_finite x -> wfold_max policy_negative_infinity x=x.
Proof.
  intros x X. unfold wfold_max.
  rewrite (proj2 (policy_less_equal_real x x X X)) by lra.
  rewrite (policy_compare_above_negative_infinity FloatOrderedLessEqual x X). reflexivity.
Qed.

Lemma wfold_max_package : forall n f, (forall k,k<=n -> policy_finite (f k)) ->
  wfold_indexed (fun k acc => wfold_max acc (f k)) policy_negative_infinity (S n)=l2_max_fold_word n f.
Proof.
  induction n; intros f F; [apply wfold_max_start,F; lia|].
  change (wfold_max (wfold_indexed (fun k acc => wfold_max acc (f k)) policy_negative_infinity (S n)) (f (S n))=
          l2_max_word (l2_max_fold_word n f) (f (S n))).
  rewrite IHn by (intros; apply F; lia). apply wfold_extrema_finite.
  - apply l2_max_fold_word_real. intros. apply F. lia.
  - apply F. lia.
Qed.

Theorem wfold35_exact : forall width base oh ow bias a y chunks carries out,
  let site:=wfold_pool_site width base oh ow in
  let lanes:=fun k => y (site k) in
  (forall k,k<4 -> policy_finite (l2ac35_lane (lanes k) bias a)) ->
  wfold_pool_check false width base oh ow (fun _ v => l2ac35_lane v bias a) y chunks carries out=true ->
  l2g_mish_word out=l2ac35_out lanes bias a.
Proof.
  intros. apply wfold_checked_order in H0. rewrite H0. unfold l2ac35_out,l2ac35_pool. f_equal.
  apply (wfold_max_package 3 (fun k => l2ac35_lane (lanes k) bias a)). intros. apply H. lia.
Qed.

Theorem wfold46_exact : forall width base oh ow bias a d y chunks carries out,
  let site:=wfold_pool_site width base oh ow in
  wfold_pool_check true width base oh ow (fun _ v => l2ac46_lane v bias a d) y chunks carries out=true ->
  out=l2ac46_out (fun k => y (site k)) bias a d.
Proof.
  intros. apply Bool.andb_true_iff in H as [Check Value]. apply Z.eqb_eq in Value.
  apply wfold_checked_order in Check. rewrite Value, Check. reflexivity.
Qed.

(** #32's original package bound counts ten rounding allowances per k8.
    Use the documented WGMMA profile (twenty) for the certified minimum. *)
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Spec.target Require Import WgmmaTf32Numerics.
From Kcert.Spec.numerics Require Import PolicySums PolicyTransport.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.numerics Require Import Tf32ConvExact Tf32ConvExactAt WgmmaPhaseWord.
Open Scope R_scope.

Definition wfold32_envelope s w x b c p v bias :=
  2*(wpc_exact_factor 20 (tg_terms s)*tg_magnitude s w x b c p+bpow radix2 (-60)+
     fp32_u*Rabs (fp32_word_real v+fp32_word_real bias))+
  fp32_u*Rabs (fp32_word_real (policy_add v bias)*2)+policy_tiny.

Theorem wfold32_wgmma_bound : forall s w x b p n bias y chunks carries out e,
  (p<tg_out_plane s)%nat -> tg_out_channels s=S n -> (tg_terms s<=tg_term_limit)%nat ->
  tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
  let v:=fun k => y (wfold_channel_site (S n) (tg_out_plane s) b p k) in
  (forall k, (k<=n)%nat -> wpc_rounded_stage s w x b k p (v k) /\ policy_finite (bias k) /\
    Rabs (fp32_word_real (v k)+fp32_word_real (bias k))<=policy_overflow /\
    Rabs (fp32_word_real (policy_add (v k) (bias k))*2)<=policy_overflow /\
    wfold32_envelope s w x b k p (v k) (bias k)<=e) ->
  wfold_channel_check (tg_out_channels s) (tg_out_plane s) b p bias l2_two y chunks carries out=true ->
  policy_finite out /\ Rabs (fp32_word_real out-
    policy_min_fold n (fun k=>(tg_exact s w x b k p+fp32_word_real (bias k))*2))<=e.
Proof.
  intros s w x b p n bias y chunks carries out e P Channels Terms WV XV WS XS v Each Check.
  destruct l2_two_value as [Two TV].
  assert (Lane: forall k, (k<=n)%nat -> policy_finite (l2_scaled32 (v k) (bias k)) /\
    Rabs (fp32_word_real (l2_scaled32 (v k) (bias k))-
      (tg_exact s w x b k p+fp32_word_real (bias k))*2)<=e).
  { intros k K. destruct (Each k K) as (Stage & BF & Room1 & Room2 & Common).
    destruct (wpc_published_exact_at _ wpc_profile_wgmma s w x b k p (v k) Terms WV XV WS XS
      (wpc_unrounded_stage _ _ _ _ _ _ _ WV XV Stage)) as [VF Conv].
    destruct (policy_transport_add_word _ _ _ _ VF BF Room1 Conv) as [AF Add].
    destruct (policy_transport_scale _ l2_two _ _ AF Two ltac:(rewrite TV; exact Room2) Add) as [SF Scale].
    split; [exact SF|]. rewrite TV,(Rabs_pos_eq 2) in Scale by lra.
    eapply Rle_trans; [|exact Common]. exact Scale. }
  rewrite Channels in Check.
  rewrite (wfold32_exact n _ b p bias y chunks carries out P (fun k K=>proj1 (Lane k K)) Check).
  fold v. destruct (l2_min_fold_word_real n _ (fun k K=>proj1 (Lane k K))) as [Finite Value].
  split; [exact Finite|].
  change (Rabs (fp32_word_real (l2_min_fold_word n (fun k => l2_scaled32 (v k) (bias k))) -
    policy_min_fold n (fun k => (tg_exact s w x b k p + fp32_word_real (bias k))*2)) <= e).
  rewrite Value. apply policy_transport_min_fold.
  intros k K. exact (proj2 (Lane k K)).
Qed.

(** A folded #32 publication has a finite package minimum over channel
    witnesses from its own guard-free run. The raw words can differ
    across runs, so the witness is local to this publication. *)
From Kcert.Analyses.numerics Require Import WgmmaFoldMachine.

Corollary wcm_store32_exact s images bias raw i out n :
  0<tg_out_plane s -> tg_out_channels s=S n ->
  wcm_store_words s 1 images bias (WcmOpMin l2_two) raw i out ->
  let plane:=tg_out_plane s in let site:=wfold_channel_site (S n) plane (i/plane) (i mod plane) in
  (forall k word,k<=n -> In (site k,word) raw -> policy_finite (l2_scaled32 word (bias k))) ->
  exists v,(forall k,k<=n -> In (site k,v k) raw) /\ out=l2_min_fold_word n (fun k=>l2_scaled32 (v k) (bias k)).
Proof.
  intros Plane OC Store plane site Finite.
  destruct (wcm_store_certificate _ _ _ _ _ _ _ Plane Store) as [y [chunks [carries [Check Incl]]]].
  rewrite OC in Check. fold plane in Check.
  assert (Members:forall k,k<=n -> In (site k,y (site k)) raw).
  { intros k K. apply Incl. unfold wfold_channel_check in Check;apply wfold_check_spec in Check as [Events _].
    rewrite Events. apply in_map_iff. exists (site k);split;[reflexivity|].
    apply in_map_iff;exists k;split;[reflexivity|apply in_seq;lia]. }
  exists (fun k=>y (site k));split;[exact Members|].
  eapply wfold32_exact;[apply Nat.mod_upper_bound;lia| |exact Check].
  intros k K;apply Finite;[exact K|apply Members,K].
Qed.

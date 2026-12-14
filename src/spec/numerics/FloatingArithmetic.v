(** * Explicit reference arithmetic; no target instruction admission. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Reals.Reals.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary BinarySingleNaN.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.ir Require Export FloatingMode.
From Kcert.Spec.numerics Require Import FlocqBridge.
Open Scope Z_scope.

Definition floating_rounding := FloatingMode.floating_rounding.
Definition reference_mode (m : floating_rounding) : BinarySingleNaN.mode :=
  match m with
  | NearestEven => mode_NE | TowardZero => mode_ZR | TowardNegative => mode_DN
  | TowardPositive => mode_UP | NearestAway => mode_NA
  end.
Inductive floating_binary_operation := FloatingAdd | FloatingMultiply | FloatingDivide | FloatingSubtract.

Definition reference_binary (f : floating_format) (m : floating_rounding)
  (op : floating_binary_operation) (x y : reference_value f) : reference_value f :=
  match op with
  | FloatingAdd => Binary.Bplus _ _ (reference_precision_positive f)
      (reference_precision_bounded f) (fun _ _ => reference_nan f) (reference_mode m) x y
  | FloatingMultiply => Binary.Bmult _ _ (reference_precision_positive f)
      (reference_precision_bounded f) (fun _ _ => reference_nan f) (reference_mode m) x y
  | FloatingDivide => Binary.Bdiv _ _ (reference_precision_positive f)
      (reference_precision_bounded f) (fun _ _ => reference_nan f) (reference_mode m) x y
  | FloatingSubtract => Binary.Bminus _ _ (reference_precision_positive f)
      (reference_precision_bounded f) (fun _ _ => reference_nan f) (reference_mode m) x y
  end.
Definition reference_fma (f : floating_format) (m : floating_rounding)
  (x y z : reference_value f) : reference_value f :=
  Binary.Bfma _ _ (reference_precision_positive f) (reference_precision_bounded f)
    (fun _ _ _ => reference_nan f) (reference_mode m) x y z.

Definition floating_binary (f : floating_format) (m : floating_rounding)
  (op : floating_binary_operation) (x y : Z) : option Z :=
  if floating_raw_validb f x && floating_raw_validb f y then
    Some (reference_to_bits f
      (reference_binary f m op (reference_from_bits f x) (reference_from_bits f y)))
  else None.
Definition floating_fma (f : floating_format) (m : floating_rounding)
  (x y z : Z) : option Z :=
  if floating_raw_validb f x && floating_raw_validb f y && floating_raw_validb f z then
    Some (reference_to_bits f
      (reference_fma f m (reference_from_bits f x) (reference_from_bits f y) (reference_from_bits f z)))
  else None.

Theorem floating_binary_spec : forall f m op x y r,
  floating_binary f m op x y = Some r <->
  floating_raw_valid f x /\ floating_raw_valid f y /\
  r = reference_to_bits f (reference_binary f m op (reference_from_bits f x) (reference_from_bits f y)).
Proof.
  intros. unfold floating_binary.
  destruct (floating_raw_validb f x && floating_raw_validb f y) eqn:H.
  - rewrite Bool.andb_true_iff, !floating_raw_validb_spec in H.
    split; intros E; [inversion E; subst; tauto | destruct E as [_ [_ ->]]; reflexivity].
  - split; [discriminate | intros [Hx [Hy _]]].
    apply floating_raw_validb_spec in Hx. apply floating_raw_validb_spec in Hy.
    rewrite Hx, Hy in H. discriminate.
Qed.
Theorem floating_fma_spec : forall f m x y z r,
  floating_fma f m x y z = Some r <->
  floating_raw_valid f x /\ floating_raw_valid f y /\ floating_raw_valid f z /\
  r = reference_to_bits f (reference_fma f m (reference_from_bits f x)
    (reference_from_bits f y) (reference_from_bits f z)).
Proof.
  intros. unfold floating_fma.
  destruct (floating_raw_validb f x && floating_raw_validb f y && floating_raw_validb f z) eqn:H.
  - rewrite !Bool.andb_true_iff, !floating_raw_validb_spec in H.
    split; intros E; [inversion E; subst; tauto | destruct E as [_ [_ [_ ->]]]; reflexivity].
  - split; [discriminate | intros [Hx [Hy [Hz _]]]].
    apply floating_raw_validb_spec in Hx. apply floating_raw_validb_spec in Hy.
    apply floating_raw_validb_spec in Hz. rewrite Hx, Hy, Hz in H. discriminate.
Qed.
Theorem floating_binary_total : forall f m op x y,
  floating_raw_valid f x -> floating_raw_valid f y ->
  exists r, floating_binary f m op x y = Some r.
Proof.
  intros f m op x y Hx Hy. eexists. apply floating_binary_spec.
  split; [exact Hx|]. split; [exact Hy|reflexivity].
Qed.
Theorem floating_fma_total : forall f m x y z,
  floating_raw_valid f x -> floating_raw_valid f y -> floating_raw_valid f z ->
  exists r, floating_fma f m x y z = Some r.
Proof.
  intros f m x y z Hx Hy Hz. eexists. apply floating_fma_spec.
  split; [exact Hx|]. split; [exact Hy|]. split; [exact Hz|reflexivity].
Qed.
Theorem floating_binary_valid : forall f m op x y r,
  floating_binary f m op x y = Some r -> floating_raw_valid f r.
Proof. intros. apply floating_binary_spec in H as [_ [_ ->]]. apply reference_bits_valid. Qed.
Theorem floating_fma_valid : forall f m x y z r,
  floating_fma f m x y z = Some r -> floating_raw_valid f r.
Proof. intros. apply floating_fma_spec in H as [_ [_ [_ ->]]]. apply reference_bits_valid. Qed.
Theorem floating_binary_decoded : forall f m op x y r,
  floating_binary f m op x y = Some r ->
  reference_from_bits f r = reference_binary f m op (reference_from_bits f x) (reference_from_bits f y).
Proof. intros. apply floating_binary_spec in H as [_ [_ ->]]. apply reference_value_roundtrip. Qed.
Theorem floating_fma_decoded : forall f m x y z r,
  floating_fma f m x y z = Some r ->
  reference_from_bits f r = reference_fma f m (reference_from_bits f x)
    (reference_from_bits f y) (reference_from_bits f z).
Proof. intros. apply floating_fma_spec in H as [_ [_ [_ ->]]]. apply reference_value_roundtrip. Qed.

Definition reference_real (f : floating_format) (v : reference_value f) : R := Binary.B2R _ _ v.
Definition reference_finite (f : floating_format) (v : reference_value f) : bool := Binary.is_finite _ _ v.
Definition reference_round (f : floating_format) (m : floating_rounding) (r : R) : R :=
  round radix2 (SpecFloat.fexp (reference_precision f) (reference_emax f)) (round_mode (reference_mode m)) r.
Definition reference_below_overflow (f : floating_format) (m : floating_rounding) (r : R) : bool :=
  Rlt_bool (Rabs (reference_round f m r)) (bpow radix2 (reference_emax f)).

Theorem reference_add_finite : forall f m x y,
  reference_finite f x = true -> reference_finite f y = true ->
  reference_below_overflow f m (reference_real f x + reference_real f y)%R = true ->
  reference_real f (reference_binary f m FloatingAdd x y) =
    reference_round f m (reference_real f x + reference_real f y)%R /\
  reference_finite f (reference_binary f m FloatingAdd x y) = true.
Proof.
  intros f m x y Hx Hy Hr.
  pose proof (Binary.Bplus_correct _ _ (reference_precision_positive f) (reference_precision_bounded f)
    (fun _ _ => reference_nan f) (reference_mode m) x y Hx Hy) as H.
  change (reference_below_overflow f m (reference_real f x + reference_real f y)%R = true) in Hr.
  unfold reference_below_overflow, reference_round, reference_real in Hr.
  rewrite Hr in H. destruct H as [Hreal [Hfinite _]]. split; assumption.
Qed.
Theorem reference_multiply_finite : forall f m x y,
  reference_finite f x = true -> reference_finite f y = true ->
  reference_below_overflow f m (reference_real f x * reference_real f y)%R = true ->
  reference_real f (reference_binary f m FloatingMultiply x y) =
    reference_round f m (reference_real f x * reference_real f y)%R /\
  reference_finite f (reference_binary f m FloatingMultiply x y) = true.
Proof.
  intros f m x y Hx Hy Hr.
  pose proof (Binary.Bmult_correct _ _ (reference_precision_positive f) (reference_precision_bounded f)
    (fun _ _ => reference_nan f) (reference_mode m) x y) as H.
  unfold reference_below_overflow, reference_round, reference_real in Hr.
  rewrite Hr in H. destruct H as [Hreal [Hfinite _]]. split; [exact Hreal|].
  unfold reference_finite in *. unfold reference_binary. rewrite Hfinite, Hx, Hy. reflexivity.
Qed.
Theorem reference_fma_finite : forall f m x y z,
  reference_finite f x = true -> reference_finite f y = true -> reference_finite f z = true ->
  reference_below_overflow f m (reference_real f x * reference_real f y + reference_real f z)%R = true ->
  reference_real f (reference_fma f m x y z) =
    reference_round f m (reference_real f x * reference_real f y + reference_real f z)%R /\
  reference_finite f (reference_fma f m x y z) = true.
Proof.
  intros f m x y z Hx Hy Hz Hr.
  pose proof (Binary.Bfma_correct _ _ (reference_precision_positive f) (reference_precision_bounded f)
    (fun _ _ _ => reference_nan f) (reference_mode m) x y z Hx Hy Hz) as H.
  unfold reference_below_overflow, reference_round, reference_real in Hr.
  cbn zeta in H. rewrite Hr in H. destruct H as [Hreal [Hfinite _]]. split; assumption.
Qed.
Theorem reference_add_overflow : forall f m x y,
  reference_finite f x = true -> reference_finite f y = true ->
  reference_below_overflow f m (reference_real f x + reference_real f y)%R = false ->
  Binary.B2FF _ _ (reference_binary f m FloatingAdd x y) =
    Binary.binary_overflow (reference_precision f) (reference_emax f) (reference_mode m) (Binary.Bsign _ _ x).
Proof.
  intros f m x y Hx Hy Hr.
  pose proof (Binary.Bplus_correct _ _ (reference_precision_positive f) (reference_precision_bounded f)
    (fun _ _ => reference_nan f) (reference_mode m) x y Hx Hy) as H.
  unfold reference_below_overflow, reference_round, reference_real in Hr.
  rewrite Hr in H. exact (proj1 H).
Qed.
Theorem reference_multiply_overflow : forall f m x y,
  reference_finite f x = true -> reference_finite f y = true ->
  reference_below_overflow f m (reference_real f x * reference_real f y)%R = false ->
  Binary.B2FF _ _ (reference_binary f m FloatingMultiply x y) =
    Binary.binary_overflow (reference_precision f) (reference_emax f) (reference_mode m)
      (xorb (Binary.Bsign _ _ x) (Binary.Bsign _ _ y)).
Proof.
  intros f m x y _ _ Hr.
  pose proof (Binary.Bmult_correct _ _ (reference_precision_positive f) (reference_precision_bounded f)
    (fun _ _ => reference_nan f) (reference_mode m) x y) as H.
  unfold reference_below_overflow, reference_round, reference_real in Hr. rewrite Hr in H. exact H.
Qed.
Theorem reference_fma_overflow : forall f m x y z,
  reference_finite f x = true -> reference_finite f y = true -> reference_finite f z = true ->
  reference_below_overflow f m (reference_real f x * reference_real f y + reference_real f z)%R = false ->
  Binary.B2FF _ _ (reference_fma f m x y z) =
    Binary.binary_overflow (reference_precision f) (reference_emax f) (reference_mode m)
      (Rlt_bool (reference_real f x * reference_real f y + reference_real f z)%R 0%R).
Proof.
  intros f m x y z Hx Hy Hz Hr.
  pose proof (Binary.Bfma_correct _ _ (reference_precision_positive f) (reference_precision_bounded f)
    (fun _ _ _ => reference_nan f) (reference_mode m) x y z Hx Hy Hz) as H.
  unfold reference_below_overflow, reference_round, reference_real in Hr.
  cbn zeta in H. rewrite Hr in H. exact H.
Qed.

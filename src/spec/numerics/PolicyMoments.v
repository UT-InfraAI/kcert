(** * Numerical-policy library (#486): the FP32 shifted-data statistics and normalize words.

    The normalization stages of the L1 and L2 studies (#288, #305, #306, #481) compute, for a group of words
    [z j], [j < n], and a shift word [k]:
    - the terms [d j = z j - k] and [q j = d j * d j];
    - partial sums [t1] of the [d j] and [t2] of the [q j], by any tree of folds;
    - [m1 = t1 / D], [sec = t2 / D], [sq = m1 * m1], [raw = sec - sq], [var = (raw <= 0 ? +0 : raw)],
      [mean = k + m1] and [denom = sqrt (var + eps)], with the word [D] of value [n];
    - the normalized word [(x - mean) / denom] of an element [x].
    Every operation is one strict nearest-even FP32 operation ([policy_subtract], [policy_multiply],
    [policy_divide], [policy_add], [policy_sqrt]).

    The sums enter only through premises [|t1 - sum d| <= A1] and [|t2 - sum q| <= A2].
    [policy_relative_fold_error] discharges a fold level from +0 whose operands are within
    [((1+u)^m - 1) Y] of their exact values with [((1+u)^(n+m) - 1) sum Y]. Applied level by level, a tree whose
    leaf-to-root paths have [L] additions gives [A1 = ((1+u)^L - 1) sum |d|] and [A2 = ((1+u)^L - 1) sum q].

    With [a j = z j - k] (exact), [Sa1 = sum |a|], [Sa2 = sum a^2] and [alpha = Sa / n = mean z - k]:
    - [policy_moments_mean]: [|mean - mean z| <= policy_mean_error], where
      [Em1 = (A1 + u Sa1)/n + u |t1/n| + 2^-150] bounds [|m1 - alpha|];
    - [policy_moments_scale]: [0 < denom] and [|denom - scale eps n z| <= policy_scale_error], from
      [E2 = A2 + u (3 + 3u + u^2) Sa2 + n 2^-150], [Esec], [Esq], [Evar = Esec + Esq + u |sec - sq|],
      [Esh = Evar + u (var + eps)] and [policy_scale_error = u sqrt sh + 2^-150 + Esh / S];
    - [policy_moments_normalize]: for any exact [mu], [S > 0] with [|mean - mu| <= Dmu] and
      [|denom - S| <= DS], the normalized word is within
      [u |s/denom| + 2^-150 + u |x - mean|/denom + (Dmu + |(x - mean)/denom| DS)/S] of [(x - mu)/S], with
      [s = x - mean] the computed difference. This is [policy_normalize_core] with the statistic errors as the
      perturbation.

    The bounds are rigorous, not first-order: the shift condition enters through [Sa1] and [Sa2]
    ([Sa2 = n (sigma^2 + (mean - k)^2)]). The premises beyond the sum bounds are the library's no-overflow
    premise [|.| <= 2^127] on each operation and [0 < eps]. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingUnary.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingComputeBridge FloatingExpInput FloatingApproxRounding
 FloatingSubtraction FloatingSqrt PolicySums PolicyOperations PolicyChains PolicyTransport PolicyNormalization.
Open Scope R_scope.

(** ** Subtraction, square root and the clamp at zero *)
Theorem policy_subtract_relative : forall x y,policy_finite x -> policy_finite y ->
 Rabs (fp32_word_real x-fp32_word_real y)<=policy_overflow ->
 policy_finite (policy_subtract x y) /\
 fp32_word_real (policy_subtract x y)=fp32_round (fp32_word_real x-fp32_word_real y) /\
 Rabs (fp32_word_real (policy_subtract x y)-(fp32_word_real x-fp32_word_real y))<=
  fp32_u*Rabs (fp32_word_real x-fp32_word_real y).
Proof.
 intros x y X Y Bound;unfold policy_subtract.
 pose proof (policy_binary_some ComputeSubtract x y X Y) as Computed.
 destruct (compute_subtract_finite_rounded Binary32 NearestEven x y _ (proj2 X) (proj2 Y) (fp32_below_overflow _ Bound) Computed)
  as [Value [Finite _]].
 change (fp32_word_real (policy_binary ComputeSubtract x y)=fp32_round (fp32_word_real x-fp32_word_real y)) in Value.
 split;[split;[apply policy_binary_valid;assumption|exact Finite]|].
 split;[exact Value|rewrite Value].
 replace (fp32_word_real x-fp32_word_real y) with (fp32_word_real x+-fp32_word_real y) by ring.
 apply policy_round_sum_relative;[apply policy_word_format|apply generic_format_opp,policy_word_format].
Qed.

Definition policy_sqrt (x:Z) : Z :=
 match floating_compute_unary Binary32 NearestEven ComputeSqrt x with Some r=>r | None=>0%Z end.
Theorem policy_sqrt_error : forall x,policy_finite x -> 0<=fp32_word_real x ->
 policy_finite (policy_sqrt x) /\
 fp32_word_real (policy_sqrt x)=fp32_round (sqrt (fp32_word_real x)) /\
 Rabs (fp32_word_real (policy_sqrt x)-sqrt (fp32_word_real x))<=fp32_u*sqrt (fp32_word_real x)+policy_tiny.
Proof.
 intros x [XV XF] Positive.
 destruct (floating_compute_unary_total Binary32 NearestEven ComputeSqrt x XV) as [r Computed].
 assert (Same:policy_sqrt x=r) by (unfold policy_sqrt;rewrite Computed;reflexivity).
 destruct (compute_sqrt_correct Binary32 NearestEven x r Computed) as [Value [Finite _]].
 change (reference_real Binary32 (reference_from_bits Binary32 x)) with (fp32_word_real x) in Value.
 change (reference_real Binary32 (reference_from_bits Binary32 r)) with (fp32_word_real r) in Value.
 rewrite Same;split;[split;[exact (floating_compute_unary_valid _ _ _ _ _ Computed)|]|split].
 - rewrite Finite;unfold fp32_word_real,reference_real in Positive.
   destruct (reference_from_bits Binary32 x) as [s|s| |s m e B];try reflexivity;try discriminate XF.
   destruct s;[|reflexivity].
   exfalso;cbn in Positive.
   assert (Negative:F2R (Float radix2 (Z.neg m) e)<0) by (apply F2R_lt_0;cbn;lia).
   cbn in Negative;lra.
 - exact Value.
 - rewrite Value;pose proof (fp32_round_error (sqrt (fp32_word_real x))) as E.
   rewrite (Rabs_pos_eq (sqrt _)) in E by apply sqrt_pos;exact E.
Qed.

(** The clamp [cmpf ole raw, +0 -> select +0 else raw]. *)
Definition policy_clamp_word (raw:Z) : Z := if Rle_dec (fp32_word_real raw) 0 then 0%Z else raw.
Lemma policy_clamp_word_real : forall raw,policy_finite raw ->
 policy_finite (policy_clamp_word raw) /\ fp32_word_real (policy_clamp_word raw)=Rmax (fp32_word_real raw) 0.
Proof.
 intros raw R;unfold policy_clamp_word;destruct (Rle_dec (fp32_word_real raw) 0) as [N|P].
 - destruct policy_zero_finite as [Z0 V0];split;[exact Z0|rewrite V0,Rmax_right;lra].
 - split;[exact R|rewrite Rmax_left;lra].
Qed.
Lemma policy_clamp_error : forall r v e,0<=v -> Rabs (r-v)<=e -> Rabs (Rmax r 0-v)<=e.
Proof.
 intros r v e V R;apply policy_abs_bounds in R;apply Rabs_le.
 destruct (Rle_dec r 0);[rewrite Rmax_right by lra|rewrite Rmax_left by lra];lra.
Qed.

(** ** A fold level with relative envelopes *)
Corollary policy_relative_fold_error : forall (w:nat->Z) (y Y:nat->R) m n,
 (forall j,(j<n)%nat -> policy_finite (w j)) -> (forall j,(j<n)%nat -> Rabs (y j)<=Y j) ->
 (forall j,(j<n)%nat -> Rabs (fp32_word_real (w j)-y j)<=((1+fp32_u)^m-1)*Y j) ->
 (1+fp32_u)^(n+m)*policy_sum n Y<=policy_overflow ->
 policy_finite (policy_fold (fun j acc=>policy_add acc (w j)) 0%Z n) /\
 Rabs (fp32_word_real (policy_fold (fun j acc=>policy_add acc (w j)) 0%Z n)-policy_sum n y)<=
  ((1+fp32_u)^(n+m)-1)*policy_sum n Y.
Proof.
 intros w y Y m n Words Ys Ws Room.
 pose proof (proj1 policy_constants_positive) as U.
 assert (A0:0<=(1+fp32_u)^m-1) by (pose proof (policy_pow_ge_one fp32_u m ltac:(lra));lra).
 assert (Pow:(1+fp32_u)^n*(1+((1+fp32_u)^m-1))=(1+fp32_u)^(n+m)) by (rewrite pow_add;ring).
 destruct (policy_add_fold_error w y Y ((1+fp32_u)^m-1) 0 n A0 (Rle_refl 0) Words Ys) as [Finite Error].
 - intros j J;rewrite Rplus_0_r;apply Ws,J.
 - rewrite Pow,Rmult_0_r,Rplus_0_r;exact Room.
 - rewrite Pow,Rmult_0_r,Rplus_0_r in Error;split;[exact Finite|exact Error].
Qed.

(** ** The terms and their sums *)
Definition policy_moment_term (z:nat->Z) (k:Z) : nat->Z := fun j=>policy_subtract (z j) k.
Definition policy_moment_square (z:nat->Z) (k:Z) : nat->Z :=
 fun j=>policy_multiply (policy_moment_term z k j) (policy_moment_term z k j).
Definition policy_shifted (z:nat->Z) (k:Z) : nat->R := fun j=>fp32_word_real (z j)-fp32_word_real k.

Lemma policy_moment_term_error : forall z k j,policy_finite (z j) -> policy_finite k ->
 Rabs (policy_shifted z k j)<=policy_overflow ->
 policy_finite (policy_moment_term z k j) /\
 Rabs (fp32_word_real (policy_moment_term z k j)-policy_shifted z k j)<=fp32_u*Rabs (policy_shifted z k j).
Proof.
 intros z k j Z K R;destruct (policy_subtract_relative (z j) k Z K R) as [F [_ E]];split;[exact F|exact E].
Qed.
Lemma policy_moment_square_error : forall z k j,policy_finite (z j) -> policy_finite k ->
 Rabs (policy_shifted z k j)<=policy_overflow ->
 Rabs (fp32_word_real (policy_moment_term z k j)*fp32_word_real (policy_moment_term z k j))<=policy_overflow ->
 policy_finite (policy_moment_square z k j) /\
 Rabs (fp32_word_real (policy_moment_square z k j)-policy_shifted z k j*policy_shifted z k j)<=
  fp32_u*(3+3*fp32_u+fp32_u*fp32_u)*(policy_shifted z k j*policy_shifted z k j)+policy_tiny.
Proof.
 intros z k j Z K R RQ.
 destruct (policy_moment_term_error z k j Z K R) as [DF DE].
 destruct (policy_multiply_error _ _ DF DF RQ) as [QF [_ QE]].
 split;[exact QF|].
 unfold policy_moment_square;set (d:=fp32_word_real (policy_moment_term z k j)) in *;set (a:=policy_shifted z k j) in *.
 pose proof (proj1 policy_constants_positive) as U.
 assert (Dd:Rabs d<=(1+fp32_u)*Rabs a).
 { pose proof (Rabs_triang (d-a) a) as T;replace (d-a+a) with d in T by ring;lra. }
 assert (Sq:Rabs (d*d)<=(1+fp32_u)*(1+fp32_u)*(a*a)).
 { rewrite Rabs_mult;pose proof (Rabs_pos d);pose proof (Rabs_pos a);
   assert (Rabs d*Rabs d<=(1+fp32_u)*Rabs a*((1+fp32_u)*Rabs a)) by (apply Rmult_le_compat;lra).
   pose proof (Rsqr_abs a) as A;unfold Rsqr in A;nra. }
 assert (Diff:Rabs (d*d-a*a)<=fp32_u*(2+fp32_u)*(a*a)).
 { replace (d*d-a*a) with ((d-a)*(d+a)) by ring;rewrite Rabs_mult.
   pose proof (Rabs_triang d a);pose proof (Rabs_pos (d-a));pose proof (Rabs_pos a).
   assert (Rabs (d-a)*Rabs (d+a)<=fp32_u*Rabs a*((2+fp32_u)*Rabs a)) by (apply Rmult_le_compat;[apply Rabs_pos|apply Rabs_pos|exact DE|lra]).
   pose proof (Rsqr_abs a) as A;unfold Rsqr in A;nra. }
 pose proof (policy_abs_sub_triangle (fp32_word_real (policy_multiply (policy_moment_term z k j) (policy_moment_term z k j))) (d*d) (a*a)).
 fold d in QE;nra.
Qed.

(** [sum (z - k) = n (mean z - k)] and [variance z = sum (z - k)^2 / n - (sum (z - k) / n)^2]. *)
Lemma policy_shifted_sum : forall n z k,(0<n)%nat ->
 policy_sum n (policy_shifted z k)/INR n=policy_mean n (fun j=>fp32_word_real (z j))-fp32_word_real k.
Proof.
 intros n z k N;unfold policy_shifted;rewrite policy_group_sum_minus,policy_sum_const.
 unfold policy_mean;pose proof (policy_group_count n N);field;lra.
Qed.
Lemma policy_shifted_variance : forall n z k,(0<n)%nat ->
 policy_variance n (fun j=>fp32_word_real (z j))=
  policy_sum n (fun j=>policy_shifted z k j*policy_shifted z k j)/INR n-
  (policy_sum n (policy_shifted z k)/INR n)*(policy_sum n (policy_shifted z k)/INR n).
Proof.
 intros n z k N.
 rewrite (policy_variance_shift_ext n (policy_shifted z k) (fun j=>fp32_word_real (z j)) (fp32_word_real k) N)
  by (intros;unfold policy_shifted;ring).
 unfold policy_variance,policy_mean;rewrite policy_group_centered;pose proof (policy_group_count n N);field;lra.
Qed.

(** ** The mean *)
Definition policy_moments_mean_word (k t1 count:Z) : Z := policy_add k (policy_divide t1 count).
Definition policy_mean_term_error (n:nat) (A1 Sa1 t1:R) : R :=
 (A1+fp32_u*Sa1)/INR n+fp32_u*Rabs (t1/INR n)+policy_tiny.
Definition policy_mean_error (n:nat) (A1 Sa1 t1 k m1:R) : R :=
 policy_mean_term_error n A1 Sa1 t1+fp32_u*Rabs (k+m1).

Lemma policy_moments_first : forall n (z:nat->Z) k t1 count A1,(0<n)%nat ->
 policy_finite k -> policy_finite t1 -> policy_finite count -> fp32_word_real count=INR n ->
 (forall j,(j<n)%nat -> policy_finite (z j) /\ Rabs (policy_shifted z k j)<=policy_overflow) ->
 Rabs (fp32_word_real t1-policy_sum n (fun j=>fp32_word_real (policy_moment_term z k j)))<=A1 ->
 Rabs (fp32_word_real t1/fp32_word_real count)<=policy_overflow ->
 policy_finite (policy_divide t1 count) /\
 Rabs (fp32_word_real (policy_divide t1 count)-policy_sum n (policy_shifted z k)/INR n)<=
  policy_mean_term_error n A1 (policy_sum n (fun j=>Rabs (policy_shifted z k j))) (fp32_word_real t1).
Proof.
 intros n z k t1 count A1 N K T C Count Words Sum Room.
 pose proof (policy_group_count n N) as NP.
 destruct (policy_divide_error t1 count T C ltac:(rewrite Count;lra) Room) as [F [_ E]].
 split;[exact F|].
 rewrite Count in E.
 assert (Terms:Rabs (policy_sum n (fun j=>fp32_word_real (policy_moment_term z k j))-policy_sum n (policy_shifted z k))<=
   fp32_u*policy_sum n (fun j=>Rabs (policy_shifted z k j))).
 { rewrite <-policy_group_sum_minus,<-policy_sum_scale;apply policy_group_sum_envelope.
   intros j J;destruct (Words j J) as [Z R];exact (proj2 (policy_moment_term_error z k j Z K R)). }
 assert (Whole:Rabs (fp32_word_real t1-policy_sum n (policy_shifted z k))<=A1+fp32_u*policy_sum n (fun j=>Rabs (policy_shifted z k j))).
 { pose proof (policy_abs_sub_triangle (fp32_word_real t1) (policy_sum n (fun j=>fp32_word_real (policy_moment_term z k j)))
     (policy_sum n (policy_shifted z k)));lra. }
 assert (Scaled:Rabs (fp32_word_real t1/INR n-policy_sum n (policy_shifted z k)/INR n)<=
   (A1+fp32_u*policy_sum n (fun j=>Rabs (policy_shifted z k j)))/INR n).
 { replace (fp32_word_real t1/INR n-policy_sum n (policy_shifted z k)/INR n) with
    ((fp32_word_real t1-policy_sum n (policy_shifted z k))*/INR n) by (field;lra).
   rewrite Rabs_mult,(Rabs_pos_eq (/INR n)) by (left;apply Rinv_0_lt_compat;lra).
   unfold Rdiv;apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;lra|exact Whole]. }
 unfold policy_mean_term_error.
 pose proof (policy_abs_sub_triangle (fp32_word_real (policy_divide t1 count)) (fp32_word_real t1/INR n)
   (policy_sum n (policy_shifted z k)/INR n));lra.
Qed.

Theorem policy_moments_mean : forall n (z:nat->Z) k t1 count A1,(0<n)%nat ->
 policy_finite k -> policy_finite t1 -> policy_finite count -> fp32_word_real count=INR n ->
 (forall j,(j<n)%nat -> policy_finite (z j) /\ Rabs (policy_shifted z k j)<=policy_overflow) ->
 Rabs (fp32_word_real t1-policy_sum n (fun j=>fp32_word_real (policy_moment_term z k j)))<=A1 ->
 Rabs (fp32_word_real t1/fp32_word_real count)<=policy_overflow ->
 Rabs (fp32_word_real k+fp32_word_real (policy_divide t1 count))<=policy_overflow ->
 policy_finite (policy_moments_mean_word k t1 count) /\
 Rabs (fp32_word_real (policy_moments_mean_word k t1 count)-policy_mean n (fun j=>fp32_word_real (z j)))<=
  policy_mean_error n A1 (policy_sum n (fun j=>Rabs (policy_shifted z k j))) (fp32_word_real t1)
   (fp32_word_real k) (fp32_word_real (policy_divide t1 count)).
Proof.
 intros n z k t1 count A1 N K T C Count Words Sum Room RoomMean.
 destruct (policy_moments_first n z k t1 count A1 N K T C Count Words Sum Room) as [MF ME].
 destruct (policy_add_relative k (policy_divide t1 count) K MF RoomMean) as [F [_ E]].
 split;[exact F|].
 assert (Mean:policy_mean n (fun j=>fp32_word_real (z j))=policy_sum n (policy_shifted z k)/INR n+fp32_word_real k)
  by (rewrite (policy_shifted_sum n z k N);ring).
 rewrite Mean.
 unfold policy_moments_mean_word,policy_mean_error.
 set (m1:=fp32_word_real (policy_divide t1 count)) in *.
 replace (policy_sum n (policy_shifted z k)/INR n+fp32_word_real k) with (fp32_word_real k+policy_sum n (policy_shifted z k)/INR n)
  by ring.
 pose proof (policy_abs_sub_triangle (fp32_word_real (policy_add k (policy_divide t1 count))) (fp32_word_real k+m1)
   (fp32_word_real k+policy_sum n (policy_shifted z k)/INR n)).
 replace (fp32_word_real k+m1-(fp32_word_real k+policy_sum n (policy_shifted z k)/INR n)) with
  (m1-policy_sum n (policy_shifted z k)/INR n) in * by ring.
 lra.
Qed.

(** ** The scale *)
Definition policy_moments_variance_word (t1 t2 count:Z) : Z :=
 policy_clamp_word (policy_subtract (policy_divide t2 count)
   (policy_multiply (policy_divide t1 count) (policy_divide t1 count))).
Definition policy_moments_shifted_word (t1 t2 count eps:Z) : Z :=
 policy_add (policy_moments_variance_word t1 t2 count) eps.
Definition policy_moments_denom_word (t1 t2 count eps:Z) : Z := policy_sqrt (policy_moments_shifted_word t1 t2 count eps).

(** The error terms, from the exact sums [Sa1], [Sa2] and the computed words [t1 t2 m1 sec sq var sh]. *)
Definition policy_second_error (n:nat) (A2 Sa2 t2:R) : R :=
 (A2+fp32_u*(3+3*fp32_u+fp32_u*fp32_u)*Sa2+INR n*policy_tiny)/INR n+fp32_u*Rabs (t2/INR n)+policy_tiny.
Definition policy_square_error (Em1 m1:R) : R := fp32_u*(m1*m1)+policy_tiny+Em1*(2*Rabs m1+Em1).
Definition policy_variance_error (n:nat) (A1 A2 Sa1 Sa2 t1 t2 m1 sec sq:R) : R :=
 policy_second_error n A2 Sa2 t2+policy_square_error (policy_mean_term_error n A1 Sa1 t1) m1+fp32_u*Rabs (sec-sq).
Definition policy_scale_error (n:nat) (A1 A2 Sa1 Sa2 t1 t2 m1 sec sq var eps sh S:R) : R :=
 fp32_u*sqrt sh+policy_tiny+(policy_variance_error n A1 A2 Sa1 Sa2 t1 t2 m1 sec sq+fp32_u*(var+eps))/S.

Lemma policy_moments_second : forall n (z:nat->Z) k t2 count A2,(0<n)%nat ->
 policy_finite k -> policy_finite t2 -> policy_finite count -> fp32_word_real count=INR n ->
 (forall j,(j<n)%nat -> policy_finite (z j) /\ Rabs (policy_shifted z k j)<=policy_overflow /\
   Rabs (fp32_word_real (policy_moment_term z k j)*fp32_word_real (policy_moment_term z k j))<=policy_overflow) ->
 Rabs (fp32_word_real t2-policy_sum n (fun j=>fp32_word_real (policy_moment_square z k j)))<=A2 ->
 Rabs (fp32_word_real t2/fp32_word_real count)<=policy_overflow ->
 policy_finite (policy_divide t2 count) /\
 Rabs (fp32_word_real (policy_divide t2 count)-policy_sum n (fun j=>policy_shifted z k j*policy_shifted z k j)/INR n)<=
  policy_second_error n A2 (policy_sum n (fun j=>policy_shifted z k j*policy_shifted z k j)) (fp32_word_real t2).
Proof.
 intros n z k t2 count A2 N K T C Count Words Sum Room.
 pose proof (policy_group_count n N) as NP.
 destruct (policy_divide_error t2 count T C ltac:(rewrite Count;lra) Room) as [F [_ E]].
 split;[exact F|].
 rewrite Count in E.
 set (Sa2:=policy_sum n (fun j=>policy_shifted z k j*policy_shifted z k j)).
 assert (Terms:Rabs (policy_sum n (fun j=>fp32_word_real (policy_moment_square z k j))-Sa2)<=
   fp32_u*(3+3*fp32_u+fp32_u*fp32_u)*Sa2+INR n*policy_tiny).
 { unfold Sa2;rewrite <-policy_group_sum_minus,<-policy_sum_scale,<-policy_sum_const,<-policy_sum_plus.
   apply policy_group_sum_envelope;intros j J;destruct (Words j J) as [Z [R RQ]].
   exact (proj2 (policy_moment_square_error z k j Z K R RQ)). }
 assert (Whole:Rabs (fp32_word_real t2-Sa2)<=A2+fp32_u*(3+3*fp32_u+fp32_u*fp32_u)*Sa2+INR n*policy_tiny).
 { pose proof (policy_abs_sub_triangle (fp32_word_real t2) (policy_sum n (fun j=>fp32_word_real (policy_moment_square z k j))) Sa2);lra. }
 assert (Scaled:Rabs (fp32_word_real t2/INR n-Sa2/INR n)<=(A2+fp32_u*(3+3*fp32_u+fp32_u*fp32_u)*Sa2+INR n*policy_tiny)/INR n).
 { replace (fp32_word_real t2/INR n-Sa2/INR n) with ((fp32_word_real t2-Sa2)*/INR n) by (field;lra).
   rewrite Rabs_mult,(Rabs_pos_eq (/INR n)) by (left;apply Rinv_0_lt_compat;lra).
   unfold Rdiv;apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;lra|exact Whole]. }
 unfold policy_second_error.
 pose proof (policy_abs_sub_triangle (fp32_word_real (policy_divide t2 count)) (fp32_word_real t2/INR n) (Sa2/INR n));lra.
Qed.

Theorem policy_moments_scale : forall n (z:nat->Z) k t1 t2 count eps A1 A2,(0<n)%nat ->
 policy_finite k -> policy_finite t1 -> policy_finite t2 -> policy_finite count -> policy_finite eps ->
 fp32_word_real count=INR n -> 0<fp32_word_real eps ->
 (forall j,(j<n)%nat -> policy_finite (z j) /\ Rabs (policy_shifted z k j)<=policy_overflow /\
   Rabs (fp32_word_real (policy_moment_term z k j)*fp32_word_real (policy_moment_term z k j))<=policy_overflow) ->
 Rabs (fp32_word_real t1-policy_sum n (fun j=>fp32_word_real (policy_moment_term z k j)))<=A1 ->
 Rabs (fp32_word_real t2-policy_sum n (fun j=>fp32_word_real (policy_moment_square z k j)))<=A2 ->
 Rabs (fp32_word_real t1/fp32_word_real count)<=policy_overflow ->
 Rabs (fp32_word_real t2/fp32_word_real count)<=policy_overflow ->
 Rabs (fp32_word_real (policy_divide t1 count)*fp32_word_real (policy_divide t1 count))<=policy_overflow ->
 Rabs (fp32_word_real (policy_divide t2 count)-
   fp32_word_real (policy_multiply (policy_divide t1 count) (policy_divide t1 count)))<=policy_overflow ->
 Rabs (fp32_word_real (policy_moments_variance_word t1 t2 count)+fp32_word_real eps)<=policy_overflow ->
 policy_finite (policy_moments_denom_word t1 t2 count eps) /\
 0<fp32_word_real (policy_moments_denom_word t1 t2 count eps) /\
 Rabs (fp32_word_real (policy_moments_denom_word t1 t2 count eps)-
   policy_scale (fp32_word_real eps) n (fun j=>fp32_word_real (z j)))<=
  policy_scale_error n A1 A2 (policy_sum n (fun j=>Rabs (policy_shifted z k j)))
   (policy_sum n (fun j=>policy_shifted z k j*policy_shifted z k j)) (fp32_word_real t1) (fp32_word_real t2)
   (fp32_word_real (policy_divide t1 count)) (fp32_word_real (policy_divide t2 count))
   (fp32_word_real (policy_multiply (policy_divide t1 count) (policy_divide t1 count)))
   (fp32_word_real (policy_moments_variance_word t1 t2 count)) (fp32_word_real eps)
   (fp32_word_real (policy_moments_shifted_word t1 t2 count eps))
   (policy_scale (fp32_word_real eps) n (fun j=>fp32_word_real (z j))).
Proof.
 intros n z k t1 t2 count eps A1 A2 N K T1 T2 C Ep Count EpsPos Words Sum1 Sum2 Room1 Room2 RoomSq RoomRaw RoomShift.
 pose proof (policy_group_count n N) as NP.
 pose proof policy_constants_positive as [U [Tiny _]].
 assert (UB:fp32_u<1/1000) by (rewrite fp32_u_value;lra).
 destruct (policy_moments_first n z k t1 count A1 N K T1 C Count (fun j J=>conj (proj1 (Words j J)) (proj1 (proj2 (Words j J))))
   Sum1 Room1) as [M1F M1E].
 destruct (policy_moments_second n z k t2 count A2 N K T2 C Count Words Sum2 Room2) as [SecF SecE].
 set (m1:=policy_divide t1 count) in *;set (sec:=policy_divide t2 count) in *.
 set (alpha:=policy_sum n (policy_shifted z k)/INR n) in *.
 set (Sa1:=policy_sum n (fun j=>Rabs (policy_shifted z k j))) in *.
 set (Sa2:=policy_sum n (fun j=>policy_shifted z k j*policy_shifted z k j)) in *.
 set (Em1:=policy_mean_term_error n A1 Sa1 (fp32_word_real t1)) in *.
 destruct (policy_multiply_error m1 m1 M1F M1F RoomSq) as [SqF [_ SqE]].
 set (sq:=policy_multiply m1 m1) in *.
 assert (SqExact:Rabs (fp32_word_real sq-alpha*alpha)<=policy_square_error Em1 (fp32_word_real m1)).
 { unfold policy_square_error.
   assert (Diff:Rabs (fp32_word_real m1*fp32_word_real m1-alpha*alpha)<=Em1*(2*Rabs (fp32_word_real m1)+Em1)).
   { replace (fp32_word_real m1*fp32_word_real m1-alpha*alpha) with
      ((fp32_word_real m1-alpha)*(fp32_word_real m1+alpha)) by ring.
     rewrite Rabs_mult.
     assert (Rabs (fp32_word_real m1+alpha)<=2*Rabs (fp32_word_real m1)+Em1).
     { replace (fp32_word_real m1+alpha) with (2*fp32_word_real m1+-(fp32_word_real m1-alpha)) by ring.
       pose proof (Rabs_triang (2*fp32_word_real m1) (-(fp32_word_real m1-alpha))) as T;rewrite Rabs_Ropp,Rabs_mult in T.
       rewrite (Rabs_pos_eq 2) in T by lra;lra. }
     apply Rmult_le_compat;[apply Rabs_pos|apply Rabs_pos|exact M1E|exact H]. }
   rewrite (Rabs_pos_eq (fp32_word_real m1*fp32_word_real m1)) in SqE by nra.
   pose proof (policy_abs_sub_triangle (fp32_word_real sq) (fp32_word_real m1*fp32_word_real m1) (alpha*alpha));lra. }
 destruct (policy_subtract_relative sec sq SecF SqF RoomRaw) as [RawF [_ RawE]].
 set (raw:=policy_subtract sec sq) in *.
 assert (Var:policy_variance n (fun j=>fp32_word_real (z j))=Sa2/INR n-alpha*alpha) by (apply policy_shifted_variance,N).
 set (sigma2:=policy_variance n (fun j=>fp32_word_real (z j))) in *.
 assert (S0:0<=sigma2) by (apply policy_variance_nonneg,N).
 set (Evar:=policy_variance_error n A1 A2 Sa1 Sa2 (fp32_word_real t1) (fp32_word_real t2) (fp32_word_real m1)
   (fp32_word_real sec) (fp32_word_real sq)).
 assert (RawExact:Rabs (fp32_word_real raw-sigma2)<=Evar).
 { unfold Evar,policy_variance_error;fold Em1.
   rewrite Var.
   replace (fp32_word_real raw-(Sa2/INR n-alpha*alpha)) with
    ((fp32_word_real raw-(fp32_word_real sec-fp32_word_real sq))+(fp32_word_real sec-Sa2/INR n)-(fp32_word_real sq-alpha*alpha)) by ring.
   pose proof (Rabs_triang ((fp32_word_real raw-(fp32_word_real sec-fp32_word_real sq))+(fp32_word_real sec-Sa2/INR n))
     (-(fp32_word_real sq-alpha*alpha))) as Tr1.
   pose proof (Rabs_triang (fp32_word_real raw-(fp32_word_real sec-fp32_word_real sq)) (fp32_word_real sec-Sa2/INR n)) as Tr2.
   rewrite Rabs_Ropp in Tr1.
   replace ((fp32_word_real raw-(fp32_word_real sec-fp32_word_real sq))+(fp32_word_real sec-Sa2/INR n)-(fp32_word_real sq-alpha*alpha))
    with ((fp32_word_real raw-(fp32_word_real sec-fp32_word_real sq))+(fp32_word_real sec-Sa2/INR n)+-(fp32_word_real sq-alpha*alpha))
    by ring.
   lra. }
 destruct (policy_clamp_word_real raw RawF) as [VarF VarV].
 assert (VarExact:Rabs (fp32_word_real (policy_moments_variance_word t1 t2 count)-sigma2)<=Evar).
 { unfold policy_moments_variance_word;fold m1 sec sq raw;rewrite VarV;apply policy_clamp_error;assumption. }
 set (var:=policy_moments_variance_word t1 t2 count) in *.
 assert (V0:0<=fp32_word_real var) by (unfold var,policy_moments_variance_word;fold m1 sec sq raw;rewrite VarV;apply Rmax_r).
 destruct (policy_add_relative var eps VarF Ep RoomShift) as [ShF [_ ShE]].
 set (sh:=policy_moments_shifted_word t1 t2 count eps) in *.
 change (policy_add var eps) with sh in ShF,ShE.
 rewrite (Rabs_pos_eq (fp32_word_real var+fp32_word_real eps)) in ShE by lra.
 assert (Sh0:0<fp32_word_real sh) by (apply policy_abs_bounds in ShE;nra).
 destruct (policy_sqrt_error sh ShF ltac:(lra)) as [DF [_ DE]].
 set (S:=policy_scale (fp32_word_real eps) n (fun j=>fp32_word_real (z j))) in *.
 assert (SP:0<S) by (apply policy_scale_positive;[exact N|exact EpsPos]).
 assert (SS:S*S=sigma2+fp32_word_real eps) by (apply policy_scale_square;[exact N|lra]).
 assert (ShExact:Rabs (fp32_word_real sh-(sigma2+fp32_word_real eps))<=Evar+fp32_u*(fp32_word_real var+fp32_word_real eps)).
 { pose proof (policy_abs_sub_triangle (fp32_word_real sh) (fp32_word_real var+fp32_word_real eps) (sigma2+fp32_word_real eps)).
   replace (fp32_word_real var+fp32_word_real eps-(sigma2+fp32_word_real eps)) with (fp32_word_real var-sigma2) in * by ring;lra. }
 assert (Root:Rabs (sqrt (fp32_word_real sh)-S)<=(Evar+fp32_u*(fp32_word_real var+fp32_word_real eps))/S).
 { pose proof (sqrt_pos (fp32_word_real sh)) as R0.
   pose proof (sqrt_sqrt (fp32_word_real sh) ltac:(lra)) as RR.
   replace (sqrt (fp32_word_real sh)-S) with ((fp32_word_real sh-(sigma2+fp32_word_real eps))/(sqrt (fp32_word_real sh)+S))
    by (rewrite <-SS,<-RR at 1;field;lra).
   unfold Rdiv;rewrite Rabs_mult,(Rabs_pos_eq (/(sqrt (fp32_word_real sh)+S))) by (left;apply Rinv_0_lt_compat;lra).
   apply Rmult_le_compat;[apply Rabs_pos|left;apply Rinv_0_lt_compat;lra|exact ShExact|apply Rinv_le_contravar;lra]. }
 assert (DenPos:0<fp32_word_real (policy_sqrt sh)).
 { destruct (policy_sqrt_error sh ShF ltac:(lra)) as [_ [Value _]];rewrite Value.
   assert (Normal:bpow radix2 (-126)<=Rabs (sqrt (fp32_word_real sh))).
   { rewrite Rabs_pos_eq by apply sqrt_pos.
     assert (Small:bpow radix2 (-149)<=fp32_word_real sh).
     { apply (generic_format_ge_bpow radix2 (FLT_exp (-149) 24));[intros e;unfold FLT_exp;lia|exact Sh0|apply policy_word_format]. }
     assert (Pow:bpow radix2 (-126)*bpow radix2 (-126)<=bpow radix2 (-149)) by (rewrite <-bpow_plus;apply bpow_le;lia).
     pose proof (bpow_ge_0 radix2 (-126)).
     rewrite <-(sqrt_square (bpow radix2 (-126))) by lra;apply sqrt_le_1_alt;lra. }
   pose proof (fp32_round_normal_error _ Normal) as E;rewrite (Rabs_pos_eq (sqrt (fp32_word_real sh))) in E by apply sqrt_pos.
   apply policy_abs_bounds in E.
   assert (0<sqrt (fp32_word_real sh)) by (apply sqrt_lt_R0;lra).
   nra. }
 unfold policy_moments_denom_word;fold sh.
 split;[exact DF|split;[exact DenPos|]].
 unfold policy_scale_error;fold Em1 Evar.
 pose proof (policy_abs_sub_triangle (fp32_word_real (policy_sqrt sh)) (sqrt (fp32_word_real sh)) S);lra.
Qed.

(** ** The normalized word *)
Definition policy_normalized_word (x mean denom:Z) : Z := policy_divide (policy_subtract x mean) denom.
Definition policy_normalize_error (x mean denom s Dmu DS S:R) : R :=
 fp32_u*Rabs (s/denom)+policy_tiny+fp32_u*Rabs (x-mean)/denom+(Dmu+Rabs ((x-mean)/denom)*DS)/S.

Theorem policy_moments_normalize : forall x mean denom mu S Dmu DS,
 policy_finite x -> policy_finite mean -> policy_finite denom -> 0<fp32_word_real denom -> 0<S ->
 Rabs (fp32_word_real mean-mu)<=Dmu -> Rabs (fp32_word_real denom-S)<=DS ->
 Rabs (fp32_word_real x-fp32_word_real mean)<=policy_overflow ->
 Rabs (fp32_word_real (policy_subtract x mean)/fp32_word_real denom)<=policy_overflow ->
 policy_finite (policy_normalized_word x mean denom) /\
 Rabs (fp32_word_real (policy_normalized_word x mean denom)-(fp32_word_real x-mu)/S)<=
  policy_normalize_error (fp32_word_real x) (fp32_word_real mean) (fp32_word_real denom)
   (fp32_word_real (policy_subtract x mean)) Dmu DS S.
Proof.
 intros x mean denom mu S Dmu DS X M D DP SP MuE DSE Room RoomQ.
 destruct (policy_subtract_relative x mean X M Room) as [SF [_ SE]].
 destruct (policy_divide_error (policy_subtract x mean) denom SF D ltac:(lra) RoomQ) as [QF [_ QE]].
 split;[exact QF|].
 unfold policy_normalized_word,policy_normalize_error.
 set (s:=fp32_word_real (policy_subtract x mean)) in *;set (d:=fp32_word_real denom) in *.
 set (xr:=fp32_word_real x) in *;set (mr:=fp32_word_real mean) in *.
 assert (Diff:Rabs (s/d-(xr-mr)/d)<=fp32_u*Rabs (xr-mr)/d).
 { replace (s/d-(xr-mr)/d) with ((s-(xr-mr))*/d) by (field;lra).
   rewrite Rabs_mult,(Rabs_pos_eq (/d)) by (left;apply Rinv_0_lt_compat;lra).
   unfold Rdiv;apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;lra|exact SE]. }
 pose proof (policy_normalize_core xr xr mu mr S d SP DP) as Core.
 rewrite Rminus_diag,Rabs_R0,Rplus_0_l in Core.
 assert (Stat:(Rabs (mr-mu)+Rabs ((xr-mr)/d)*Rabs (d-S))/S<=(Dmu+Rabs ((xr-mr)/d)*DS)/S).
 { unfold Rdiv at 1 3;apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;lra|].
   pose proof (Rabs_pos ((xr-mr)/d));assert (Rabs ((xr-mr)/d)*Rabs (d-S)<=Rabs ((xr-mr)/d)*DS) by (apply Rmult_le_compat_l;lra);lra. }
 pose proof (policy_abs_sub_triangle (fp32_word_real (policy_divide (policy_subtract x mean) denom)) (s/d) ((xr-mu)/S)).
 pose proof (policy_abs_sub_triangle (s/d) ((xr-mr)/d) ((xr-mu)/S)).
 lra.
Qed.

(** ** One group: the premises of the mean and the scale together *)
Definition policy_moments_premises (n:nat) (z:nat->Z) (k t1 t2 count eps:Z) (A1 A2:R) : Prop :=
 (0<n)%nat /\ policy_finite k /\ policy_finite t1 /\ policy_finite t2 /\ policy_finite count /\ policy_finite eps /\
 fp32_word_real count=INR n /\ 0<fp32_word_real eps /\
 (forall j,(j<n)%nat -> policy_finite (z j) /\ Rabs (policy_shifted z k j)<=policy_overflow /\
   Rabs (fp32_word_real (policy_moment_term z k j)*fp32_word_real (policy_moment_term z k j))<=policy_overflow) /\
 Rabs (fp32_word_real t1-policy_sum n (fun j=>fp32_word_real (policy_moment_term z k j)))<=A1 /\
 Rabs (fp32_word_real t2-policy_sum n (fun j=>fp32_word_real (policy_moment_square z k j)))<=A2 /\
 Rabs (fp32_word_real t1/fp32_word_real count)<=policy_overflow /\
 Rabs (fp32_word_real t2/fp32_word_real count)<=policy_overflow /\
 Rabs (fp32_word_real k+fp32_word_real (policy_divide t1 count))<=policy_overflow /\
 Rabs (fp32_word_real (policy_divide t1 count)*fp32_word_real (policy_divide t1 count))<=policy_overflow /\
 Rabs (fp32_word_real (policy_divide t2 count)-
   fp32_word_real (policy_multiply (policy_divide t1 count) (policy_divide t1 count)))<=policy_overflow /\
 Rabs (fp32_word_real (policy_moments_variance_word t1 t2 count)+fp32_word_real eps)<=policy_overflow.

Theorem policy_moments_statistics : forall n z k t1 t2 count eps A1 A2,
 policy_moments_premises n z k t1 t2 count eps A1 A2 ->
 policy_finite (policy_moments_mean_word k t1 count) /\
 Rabs (fp32_word_real (policy_moments_mean_word k t1 count)-policy_mean n (fun j=>fp32_word_real (z j)))<=
  policy_mean_error n A1 (policy_sum n (fun j=>Rabs (policy_shifted z k j))) (fp32_word_real t1)
   (fp32_word_real k) (fp32_word_real (policy_divide t1 count)) /\
 policy_finite (policy_moments_denom_word t1 t2 count eps) /\
 0<fp32_word_real (policy_moments_denom_word t1 t2 count eps) /\
 Rabs (fp32_word_real (policy_moments_denom_word t1 t2 count eps)-
   policy_scale (fp32_word_real eps) n (fun j=>fp32_word_real (z j)))<=
  policy_scale_error n A1 A2 (policy_sum n (fun j=>Rabs (policy_shifted z k j)))
   (policy_sum n (fun j=>policy_shifted z k j*policy_shifted z k j)) (fp32_word_real t1) (fp32_word_real t2)
   (fp32_word_real (policy_divide t1 count)) (fp32_word_real (policy_divide t2 count))
   (fp32_word_real (policy_multiply (policy_divide t1 count) (policy_divide t1 count)))
   (fp32_word_real (policy_moments_variance_word t1 t2 count)) (fp32_word_real eps)
   (fp32_word_real (policy_moments_shifted_word t1 t2 count eps))
   (policy_scale (fp32_word_real eps) n (fun j=>fp32_word_real (z j))).
Proof.
 intros n z k t1 t2 count eps A1 A2
  [N [K [T1 [T2 [C [Ep [Count [EpsPos [Words [S1 [S2 [R1 [R2 [RM [RQ [RR RS]]]]]]]]]]]]]]]].
 destruct (policy_moments_mean n z k t1 count A1 N K T1 C Count
   (fun j J=>conj (proj1 (Words j J)) (proj1 (proj2 (Words j J)))) S1 R1 RM) as [MF ME].
 destruct (policy_moments_scale n z k t1 t2 count eps A1 A2 N K T1 T2 C Ep Count EpsPos Words S1 S2 R1 R2 RQ RR RS)
  as [DF [DP DE]].
 exact (conj MF (conj ME (conj DF (conj DP DE)))).
Qed.

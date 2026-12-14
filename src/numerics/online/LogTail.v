(** Logarithmic epilogues for the online and three-pass row reductions (#1061).
    Both use the declared fp32-log-approx/v1 on the computed shifted sum.
    The error from this sum is absolute in the logarithmic result. *)
From Stdlib Require Import Reals.Reals ZArith.ZArith Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingResult.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput
 FloatingComputeBridge FloatingApproxRounding FloatingSubtraction FloatingLogBound
 PolicyTransport PolicySums PolicyOperations PolicyBracket PolicyTelescoping PolicySoftmax PolicySoftmaxWords.
From Kcert.Numerics.online Require Import RescaledSum RowTail.
Open Scope R_scope.

Definition row_log_error kappa c := (1+/2097152)*(/(1-c)-1)+kappa/2097152.
Definition row_lse_output M S := policy_add (policy_log S) M.
Definition row_log_softmax_output v M S := policy_subtract (policy_subtract v M) (policy_log S).

Theorem row_log_sum_bound : forall W x M S kappa c,
 row_sum_budget W x M S kappa c ->
 let A:=policy_exp_sum W (fun j=>fp32_word_real (x j)-fp32_word_real M) in
 policy_finite (policy_log S) /\
 Rabs (fp32_word_real (policy_log S)-ln A)<=row_log_error kappa c /\
 Rabs (fp32_word_real (policy_log S))<=10000000.
Proof.
 intros W x M S kappa c [[MF [Below Attained]] [Width [K0 [Load
  [a [lo [hi [err [C [A0 [Low [Hi [High [Abs Total]]]]]]]]]]]]]] A.
 pose proof (policy_exp_sum_shifted_range W (fun j=>fp32_word_real (x j)) _ Below Attained)
  as Mass;change (1<=A<=INR W) in Mass.
 destruct Total as [SF [_ [Err [Bounds _]]]].
 pose proof policy_u_range as U.
 assert (Tiny:0<row_sum_tiny) by (unfold row_sum_tiny;lra).
 assert (UK:0<=fp32_u*kappa) by nra.
 assert (C0:0<=c) by lra.
 destruct (row_sum_factors kappa a lo hi err K0 A0 Low Hi High (conj Err Abs) ltac:(lra))
  as [Left Right];rewrite <-C in Left,Right.
 pose proof (policy_lower_average W (fun j=>fp32_word_real (x j)-fp32_word_real M)
   fp32_u kappa ltac:(lra) Width (proj1 Mass)) as Lower.
 pose proof (policy_upper_average W (fun j=>fp32_word_real (x j)-fp32_word_real M)
   fp32_u kappa ltac:(lra) Width (proj1 Mass)) as Upper.
 change (exp (-(fp32_u*kappa))*A<=policy_sum W (row_lower x (fp32_word_real M))) in Lower.
 change (policy_sum W (row_upper x (fp32_word_real M))<=exp (fp32_u*kappa)*A) in Upper.
 assert (LR:(1-c)*A<=fp32_word_real S<=/(1-c)*A).
 { apply Rmult_le_compat_r with (r:=A) in Left,Right;try lra.
   apply Rmult_le_compat_l with (r:=lo) in Lower;[|lra].
   apply Rmult_le_compat_l with (r:=hi) in Upper;[|lra].
   assert (err<=err*A) by nra.
   split;nra. }
 assert (SP:0<fp32_word_real S) by nra.
 destruct (policy_log_word S SF SP) as [LF Log].
 pose proof (policy_ln_ratio (fp32_word_real S) A (1-c) (/(1-c)) ltac:(lra) ltac:(lra) LR) as Ratio.
 unfold policy_lse_lambda in Ratio;rewrite Rmax_left in Ratio by lra.
 assert (LA:0<=ln A<=kappa).
 { split;[rewrite <-ln_1;apply policy_ln_le;lra|rewrite <-(ln_exp kappa);apply policy_ln_le;lra]. }
 assert (Small:/(1-c)<=4/3) by (rewrite <-(Rinv_inv (4/3));apply Rinv_le_contravar;lra).
 apply Rabs_le_inv in Ratio.
 assert (LS:Rabs (ln (fp32_word_real S))<=kappa+(/(1-c)-1)) by (apply Rabs_le;lra).
 apply Rabs_le_inv in Log.
 assert (Bound:Rabs (fp32_word_real (policy_log S)-ln A)<=row_log_error kappa c)
  by (unfold row_log_error;apply Rabs_le;lra).
 split;[exact LF|split;[exact Bound|]].
 rewrite fp32_u_value in C;unfold row_log_error in Bound;apply Rabs_le_inv in Bound.
 apply Rabs_le;lra.
Qed.

(** The rounded result is at least as close to the exact sum/difference as
    the original finite operand. Even at max-finite, a log correction of
    this size cannot bridge the gap to the FP32 overflow threshold. *)
Lemma row_log_headroom : forall w v,policy_finite w -> Rabs (v-fp32_word_real w)<=10000000 ->
 reference_below_overflow Binary32 NearestEven v=true.
Proof.
 intros w v [Valid Finite] Small.
 pose proof (fp32_round_nearest v w Finite) as Near.
 rewrite (Rabs_minus_sym (fp32_word_real w) v) in Near.
 pose proof (fp32_finite_magnitude_bound w Valid Finite) as Max.
 assert (Round:Rabs (fp32_round v-v)<=10000000) by lra.
 apply Rabs_le_inv in Round,Small,Max.
 unfold reference_below_overflow;apply Rlt_bool_true;rewrite fp32_overflow_value.
 fold (fp32_round v);unfold fp32_max_real in Max.
 assert (Rabs (fp32_round v)<=340282346638528859811704183484536925440)
  by (apply Rabs_le;lra).
 lra.
Qed.

(** Compose one strict rounding with the error already present in its input. *)
Lemma row_log_round_error : forall rounded input exact e,
 Rabs (rounded-input)<=fp32_u*Rabs input -> Rabs (input-exact)<=e ->
 Rabs (rounded-exact)<=fp32_u*Rabs exact+(1+fp32_u)*e.
Proof.
 intros rounded input exact e Round Error.
 pose proof (policy_abs_sub_triangle rounded input exact) as Tri.
 pose proof (Rabs_triang (input-exact) exact) as Size.
 replace (input-exact+exact) with input in Size by ring.
 pose proof policy_u_range;nra.
Qed.

Theorem row_lse_bound : forall W x M S kappa c,
 row_sum_budget W x M S kappa c ->
 let y:=policy_lse W (policy_row_values x) in
 policy_finite (row_lse_output M S) /\
 Rabs (fp32_word_real (row_lse_output M S)-y)<=fp32_u*Rabs y+(1+fp32_u)*row_log_error kappa c.
Proof.
 intros W x M S kappa c Budget y.
 destruct (row_log_sum_bound _ _ _ _ _ _ Budget) as [LF [Error Small]].
 destruct Budget as [[MF [_ [j [J _]]]] _].
 pose proof (policy_lse_shift W (policy_row_values x) (fp32_word_real M) ltac:(lia)) as Shift.
 unfold policy_lse at 1 in Shift;fold y in Shift;unfold policy_row_values in Shift.
 set (L:=policy_log S) in *.
 set (v:=fp32_word_real L+fp32_word_real M).
 assert (Room:reference_below_overflow Binary32 NearestEven v=true).
 { apply (row_log_headroom M v MF);unfold v;replace (_+_-_) with (fp32_word_real L) by ring;exact Small. }
 pose proof (policy_binary_some ComputeAdd L M LF MF) as Computed.
 rewrite (floating_compute_binary_reference Binary32 NearestEven FloatingAdd) in Computed.
 apply floating_binary_decoded in Computed.
 destruct (reference_add_finite Binary32 NearestEven _ _ (proj2 LF) (proj2 MF) Room) as [Value Finite].
 rewrite <-Computed in Value,Finite.
 change (fp32_word_real (policy_add L M)=fp32_round v) in Value.
 split;[split;[apply policy_binary_valid;assumption|exact Finite]|].
 unfold row_lse_output;fold L;rewrite Value.
 apply (row_log_round_error _ v).
 - apply policy_round_sum_relative;apply policy_word_format.
 - unfold v;apply Rabs_le_inv in Error;apply Rabs_le;lra.
Qed.

(** The first subtraction may overflow on a finite row. The branch is
    determined by the exact difference and hence is common to both trees. *)
Theorem row_log_softmax_bound : forall W x M S kappa c i,
 row_finite W x -> (i<W)%nat -> row_sum_budget W x M S kappa c ->
 let d:=fp32_word_real (x i)-fp32_word_real M in
 let y:=policy_log_softmax W (policy_row_values x) i in
 let out:=row_log_softmax_output (x i) M S in
 if reference_below_overflow Binary32 NearestEven d then
  policy_finite out /\ Rabs (fp32_word_real out-y)<=
   (2+fp32_u)*fp32_u*Rabs y+(1+fp32_u)*row_log_error kappa c
 else out=policy_negative_infinity.
Proof.
 intros W x M S kappa c i Finite I Budget d y out.
 destruct (row_log_sum_bound _ _ _ _ _ _ Budget) as [LF [Error Small]].
 destruct Budget as [[MF [Below Attained]] _].
 pose proof (Finite i I) as XF.
 pose proof (policy_lse_shift W (policy_row_values x) (fp32_word_real M) ltac:(lia)) as Shift.
 unfold policy_lse at 1 in Shift.
 pose proof (policy_exp_sum_shifted_range W (policy_row_values x) (fp32_word_real M) Below Attained) as Mass.
 set (A:=policy_exp_sum W (fun j=>policy_row_values x j-fp32_word_real M)) in *.
 change (Rabs (fp32_word_real (policy_log S)-ln A)<=row_log_error kappa c) in Error.
 assert (Y:y=d-ln A) by (unfold y,policy_log_softmax,d,policy_row_values in *;lra).
 assert (LA:0<=ln A) by (rewrite <-ln_1;apply policy_ln_le;lra).
 assert (D0:d<=0) by (unfold d;pose proof (Below i I);lra).
 set (D:=policy_subtract (x i) M).
 destruct (reference_below_overflow Binary32 NearestEven d) eqn:Head.
 - destruct (compute_subtract_finite_rounded _ _ _ _ _ (proj2 XF) (proj2 MF) Head
    (policy_binary_some ComputeSubtract _ _ XF MF)) as [Value [DF _]].
   assert (DF':policy_finite D) by (split;[apply policy_binary_valid;assumption|exact DF]).
   change (fp32_word_real D=fp32_round d) in Value.
   pose proof (policy_round_sum_relative _ _ (policy_word_format (x i))
    (generic_format_opp _ _ _ (policy_word_format M))) as First.
   change (Rabs (fp32_round d-d)<=fp32_u*Rabs d) in First.
   rewrite <-Value in First.
   set (v:=fp32_word_real D-fp32_word_real (policy_log S)).
   assert (Room:reference_below_overflow Binary32 NearestEven v=true).
   { apply (row_log_headroom D v DF');unfold v.
     replace (_-_-_) with (-fp32_word_real (policy_log S)) by ring;rewrite Rabs_Ropp;exact Small. }
   destruct (compute_subtract_finite_rounded _ _ _ _ _ DF (proj2 LF) Room
    (policy_binary_some ComputeSubtract _ _ DF' LF)) as [Final [OF _]].
   change (fp32_word_real out=fp32_round v) in Final.
   split;[split;[apply policy_binary_valid;assumption|exact OF]|];rewrite Final.
   assert (Dy:Rabs d<=Rabs y) by (rewrite !Rabs_left1;lra).
   assert (Input:Rabs (v-y)<=fp32_u*Rabs y+row_log_error kappa c).
   { apply Rabs_le_inv in First,Error;unfold v;pose proof policy_u_range.
     apply Rabs_le;split;nra. }
   pose proof (row_log_round_error (fp32_round v) v y _ ltac:(apply policy_round_sum_relative;
     [apply policy_word_format|apply generic_format_opp,policy_word_format]) Input).
   nra.
 - destruct (policy_subtract_nonpositive (x i) M XF MF (Below i I)) as [[DF _]|[Inf _]].
   + destruct (compute_subtract_overflow _ _ _ _ _ (proj2 XF) (proj2 MF) Head
       (policy_binary_some ComputeSubtract _ _ XF MF)) as [Over _].
     destruct DF as [_ DF].
     unfold policy_subtract in DF.
     destruct (reference_from_bits Binary32 (policy_binary ComputeSubtract (x i) M));
      discriminate.
   + unfold out,row_log_softmax_output;rewrite Inf;apply policy_subtract_from_negative_infinity;exact LF.
Qed.

Definition row_log_relative (normalize:bool) :=
 if normalize then (2+fp32_u)*fp32_u else fp32_u.
Definition row_log_absolute kappa c := (1+fp32_u)*row_log_error kappa c.
Definition row_log_output (normalize:bool) v M S :=
 if normalize then row_log_softmax_output v M S else row_lse_output M S.
Definition row_log_exact (normalize:bool) W x i :=
 if normalize then policy_log_softmax W (policy_row_values x) i else policy_lse W (policy_row_values x).

(** On both sides the attained maximum has the same real value (the
    selected signed-zero word may differ). Thus the overflow test agrees. *)
Definition row_log_comparison normalize W x i Mc Sc Mr Sr kappa cc cr : Prop :=
 let y:=row_log_exact normalize W x i in
 let yc:=row_log_output normalize (x i) Mc Sc in
 let yr:=row_log_output normalize (x i) Mr Sr in
 let bc:=row_log_relative normalize*Rabs y+row_log_absolute kappa cc in
 let br:=row_log_relative normalize*Rabs y+row_log_absolute kappa cr in
 bc<=br /\
 if (normalize && negb (reference_below_overflow Binary32 NearestEven
    (fp32_word_real (x i)-fp32_word_real Mr)))%bool then
  yc=policy_negative_infinity /\ yr=policy_negative_infinity
 else policy_finite yc /\ policy_finite yr /\
  Rabs (fp32_word_real yc-y)<=bc /\ Rabs (fp32_word_real yr-y)<=br /\
  Rabs (fp32_word_real yc-fp32_word_real yr)<=bc+br.

Theorem row_log_refines : forall normalize W x i Mc Sc Mr Sr kappa cc cr,
 row_finite W x -> (i<W)%nat -> row_sum_budget W x Mc Sc kappa cc ->
 row_sum_budget W x Mr Sr kappa cr -> cc<=cr ->
 row_log_comparison normalize W x i Mc Sc Mr Sr kappa cc cr.
Proof.
 intros normalize W x i Mc Sc Mr Sr kappa cc cr Finite I Cand Ref Order.
 unfold row_log_comparison.
 set (y:=row_log_exact normalize W x i).
 set (yc:=row_log_output normalize (x i) Mc Sc).
 set (yr:=row_log_output normalize (x i) Mr Sr).
 set (bc:=row_log_relative normalize*Rabs y+row_log_absolute kappa cc).
 set (br:=row_log_relative normalize*Rabs y+row_log_absolute kappa cr).
 pose proof Cand as HC;destruct Cand as [[_ [Bc [jc [Jc Ec]]]] _].
 pose proof Ref as HR;destruct Ref as [[_ [Br [jr [Jr Er]]]] [_ [_ [Load _]]]].
 assert (Same:fp32_word_real Mc=fp32_word_real Mr)
  by (pose proof (Bc jr Jr);pose proof (Br jc Jc);lra).
 split.
 - assert (Inv:/(1-cc)<=/(1-cr)) by (apply Rinv_le_contravar;lra).
   unfold bc,br,row_log_absolute,row_log_error;pose proof policy_u_range;nra.
 - assert (Pair:forall vc vr target b1 b2,policy_finite vc /\ Rabs (fp32_word_real vc-target)<=b1 ->
    policy_finite vr /\ Rabs (fp32_word_real vr-target)<=b2 ->
    policy_finite vc /\ policy_finite vr /\ Rabs (fp32_word_real vc-target)<=b1 /\
    Rabs (fp32_word_real vr-target)<=b2 /\ Rabs (fp32_word_real vc-fp32_word_real vr)<=b1+b2).
   { intros vc vr target b1 b2 [CF CB] [RF RB].
     pose proof (policy_abs_sub_triangle (fp32_word_real vc) target (fp32_word_real vr)) as T.
     rewrite (Rabs_minus_sym target (fp32_word_real vr)) in T;refine (conj CF (conj RF (conj CB (conj RB _))));lra. }
   destruct normalize.
   + pose proof (row_log_softmax_bound _ _ _ _ _ _ i Finite I HC) as C.
     pose proof (row_log_softmax_bound _ _ _ _ _ _ i Finite I HR) as R.
     cbv zeta in C,R;rewrite Same in C.
     destruct (reference_below_overflow Binary32 NearestEven (fp32_word_real (x i)-fp32_word_real Mr));
      cbn [andb negb];[eapply Pair;[exact C|exact R]|exact (conj C R)].
   + cbn [andb];eapply Pair;[apply row_lse_bound;exact HC|apply row_lse_bound;exact HR].
Qed.

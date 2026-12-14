(** * Source-bound numerical policy of the MSE loss tree (#418, second package).
    [mse_output] is the four-stage source of [workload.py] operation by
    operation: stage 1 folds [d * d], [d = p - t], from [+0] over increasing
    rows and lanes of each packet; two [sum] stages fold the row-major
    [[rows, width]] views of the previous stage over increasing rows from
    [+0]; the mean stage folds the last values from [+0] and divides by the
    element count. A tree is [(groups, rows, packets, lanes, rows1, width1,
    rows2, width2)] with [groups * packets = rows1 * width1] and
    [width1 = rows2 * width2]; element [(g, r, j, k)] of the inputs is
    [g*(rows*packets*lanes) + r*(packets*lanes) + j*lanes + k].

    [mse_tree_sum_bound] proves the README's policy at the original tree
    [(128, 256, 8192, 4, 128, 8192, 64, 128)]: the tree sum is within
    [gamma_1340 = (1+u)^1340 - 1 <= 1340u/(1-1340u) < 7.99e-5] of the exact sum of
    the same rounded squares, and the division by [2^30] is exact unless the
    quotient is subnormal. [mse_original_bound] relates the output to the
    exact real mean of [(p_i - t_i)^2]. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput FloatingApproxRounding FloatingUnits
 FloatingComputeBridge FloatingSubtraction
 PolicySums PolicyOperations PolicyBracket.
Open Scope R_scope.

(** ** The four source stages *)
Definition mse_square (p q:nat->Z) i :=
 let d:=policy_subtract (p i) (q i) in policy_multiply d d.
Definition mse_index G P L g r j k := (g*(G*(P*L))+r*(P*L)+j*L+k)%nat.
(** [mse_index] takes the rows per group as its first argument. *)
Definition mse_partial Rg P L (p q:nat->Z) m :=
 policy_fold_add 0%Z (Rg*L) (fun s=>mse_square p q (mse_index Rg P L (m/P) (s/L) (m mod P) (s mod L))).
Definition mse_column rows width (input:nat->Z) c := policy_fold_add 0%Z rows (fun r=>input (r*width+c)%nat).
Definition mse_sum1 Rg P L R1 W1 p q := mse_column R1 W1 (mse_partial Rg P L p q).
Definition mse_sum2 Rg P L R1 W1 R2 W2 p q := mse_column R2 W2 (mse_sum1 Rg P L R1 W1 p q).
Definition mse_total Rg P L R1 W1 R2 W2 p q := policy_fold_add 0%Z W2 (mse_sum2 Rg P L R1 W1 R2 W2 p q).
Definition mse_output Rg P L R1 W1 R2 W2 p q count := policy_divide (mse_total Rg P L R1 W1 R2 W2 p q) count.
Definition mse_count G Rg P L := (G*(Rg*(P*L)))%nat.

(** ** One rounded square *)
Theorem mse_square_word : forall p q i,policy_finite (p i) -> policy_finite (q i) ->
 Rabs (fp32_word_real (p i)-fp32_word_real (q i))<=1099511627776 ->
 policy_word (mse_square p q i) ((1-fp32_u)^3*(fp32_word_real (p i)-fp32_word_real (q i))^2)
  ((1+fp32_u)^3*(fp32_word_real (p i)-fp32_word_real (q i))^2) policy_tiny.
Proof.
 intros p q i P Q Bound;unfold mse_square;cbv zeta.
 pose proof policy_u_range as U;pose proof policy_constants_positive as [_ [Tiny _]].
 set (D:=fp32_word_real (p i)-fp32_word_real (q i)) in *.
 set (d:=policy_subtract (p i) (q i)).
 assert (Small:Rabs (fp32_word_real (p i)+-fp32_word_real (q i))<=policy_overflow)
  by (unfold policy_overflow;fold (Rminus (fp32_word_real (p i)) (fp32_word_real (q i)));fold D;lra).
 pose proof (policy_binary_some ComputeSubtract (p i) (q i) P Q) as Computed.
 assert (Head:reference_below_overflow Binary32 NearestEven D=true).
 { apply fp32_below_overflow;unfold policy_overflow in Small;unfold D,Rminus;lra. }
 destruct (compute_subtract_finite_rounded Binary32 NearestEven (p i) (q i) _ (proj2 P) (proj2 Q) Head Computed)
  as [Value [Finite _]].
 change (fp32_word_real (policy_binary ComputeSubtract (p i) (q i))=fp32_round D) in Value.
 assert (DF:policy_finite d) by (split;[apply policy_binary_valid;assumption|exact Finite]).
 pose proof (policy_round_sum_relative (fp32_word_real (p i)) (-fp32_word_real (q i)) (policy_word_format (p i))
  (generic_format_opp _ _ _ (policy_word_format (q i)))) as Error.
 fold (Rminus (fp32_word_real (p i)) (fp32_word_real (q i))) in Error;fold D in Error.
 assert (DV:fp32_word_real d=fp32_round D) by exact Value.
 rewrite <-DV in Error.
 assert (Square:(1-fp32_u)^2*D^2<=fp32_word_real d*fp32_word_real d<=(1+fp32_u)^2*D^2).
 { apply Rabs_le_inv in Error.
   assert (Abs:Rabs (fp32_word_real d)<=(1+fp32_u)*Rabs D /\ (1-fp32_u)*Rabs D<=Rabs (fp32_word_real d)).
   { pose proof (Rabs_triang_inv (fp32_word_real d) D);pose proof (Rabs_triang_inv D (fp32_word_real d)).
     rewrite (Rabs_minus_sym D) in *.
     assert (Rabs (fp32_word_real d-D)<=fp32_u*Rabs D) by (apply Rabs_le;lra).
     split;lra. }
   replace (fp32_word_real d*fp32_word_real d) with (Rabs (fp32_word_real d)^2)
    by (rewrite <-Rsqr_pow2,<-Rsqr_abs;unfold Rsqr;ring).
   replace (D^2) with (Rabs D^2) by (rewrite <-!Rsqr_pow2,<-Rsqr_abs;reflexivity).
   pose proof (Rabs_pos D);pose proof (Rabs_pos (fp32_word_real d)).
   destruct Abs as [A1 A2].
   split.
   - replace ((1-fp32_u)^2*Rabs D^2) with (((1-fp32_u)*Rabs D)^2) by ring.
     apply pow_incr;split;[nra|exact A2].
   - replace ((1+fp32_u)^2*Rabs D^2) with (((1+fp32_u)*Rabs D)^2) by ring.
     apply pow_incr;split;[lra|exact A1]. }
 assert (DBound:fp32_word_real d*fp32_word_real d<=4*1099511627776^2).
 { assert (D^2<=1099511627776^2) by (rewrite <-(pow2_abs D);apply pow_incr;split;[apply Rabs_pos|exact Bound]).
   assert ((1+fp32_u)^2<=4) by (cbn;nra).
   assert (0<=D^2) by apply pow2_ge_0;nra. }
 assert (Product:Rabs (fp32_word_real d*fp32_word_real d)<=policy_overflow).
 { rewrite Rabs_pos_eq by (assert (0<=fp32_word_real d*fp32_word_real d) by nra;lra).
   unfold policy_overflow;lra. }
 destruct (policy_multiply_error d d DF DF Product) as [F [MV Rounding]].
 assert (NN:0<=fp32_word_real (policy_multiply d d)) by (rewrite MV;apply policy_round_nonneg;nra).
 assert (Pos:0<=fp32_word_real d*fp32_word_real d) by nra.
 rewrite (Rabs_pos_eq (fp32_word_real d*fp32_word_real d)) in Rounding by exact Pos.
 apply Rabs_le_inv in Rounding.
 assert (0<=D^2) by apply pow2_ge_0.
 assert (0<=(1-fp32_u)^2) by apply pow2_ge_0.
 split;[exact F|].
 change ((1-fp32_u)^3) with ((1-fp32_u)*(1-fp32_u)^2);change ((1+fp32_u)^3) with ((1+fp32_u)*(1+fp32_u)^2).
 assert (L0:0<=(1-fp32_u)*(1-fp32_u)^2*D^2) by (apply Rmult_le_pos;[apply Rmult_le_pos;lra|lra]).
 assert (LH:(1-fp32_u)*(1-fp32_u)^2*D^2<=(1+fp32_u)*(1+fp32_u)^2*D^2).
 { apply Rmult_le_compat_r;[lra|apply Rmult_le_compat;[lra|lra|lra|cbn;nra]]. }
 assert ((1-fp32_u)*((1-fp32_u)^2*D^2)<=(1-fp32_u)*(fp32_word_real d*fp32_word_real d))
  by (apply Rmult_le_compat_l;lra).
 assert ((1+fp32_u)*(fp32_word_real d*fp32_word_real d)<=(1+fp32_u)*((1+fp32_u)^2*D^2))
  by (apply Rmult_le_compat_l;lra).
 split;[split;assumption|split;[lra|split;[split;lra|exact NN]]].
Qed.

(** ** One level of the tree: a fold from [+0] of [S n] subtrees, each with
    [a] roundings on its paths and [count] leaves of weight at most [emax]. *)
Theorem mse_level : forall n a count (term:nat->Z) (E:nat->R) kl kh alpha emax,
 0<=kl<=kh -> 0<=alpha -> 0<=emax ->
 (forall r,(r<S n)%nat->policy_word (term r) ((1-fp32_u)^a*(kl*E r)) ((1+fp32_u)^a*(kh*E r))
   ((1+fp32_u)^a*(INR count*alpha)) /\ 0<=E r<=INR count*emax) ->
 (1+fp32_u)^(a+n)*(INR (S n*count)*(kh*emax+alpha))<=policy_overflow ->
 policy_word (policy_fold_add 0%Z (S n) term) ((1-fp32_u)^(a+n)*(kl*policy_sum (S n) E))
   ((1+fp32_u)^(a+n)*(kh*policy_sum (S n) E)) ((1+fp32_u)^(a+n)*(INR (S n*count)*alpha)) /\
 0<=policy_sum (S n) E<=INR (S n*count)*emax.
Proof.
 intros n a count term E kl kh alpha emax K A M Terms Bound.
 pose proof policy_u_range as U.
 pose proof (policy_pow_ge_one fp32_u a ltac:(lra)) as GA;pose proof (policy_pow_ge_one fp32_u n ltac:(lra)) as GN.
 pose proof (policy_pow_lower_range fp32_u a ltac:(lra)) as LA.
 assert (Mass:0<=policy_sum (S n) E<=INR (S n*count)*emax).
 { split;[apply policy_sum_nonneg;intros r R;apply Terms;exact R|].
   rewrite mult_INR,Rmult_assoc;apply policy_sum_bounded;intros r R;apply Terms;exact R. }
 split;[|exact Mass].
 pose proof (policy_fold_add_zero_word n term (fun r=>(1-fp32_u)^a*(kl*E r)) (fun r=>(1+fp32_u)^a*(kh*E r))
  (fun _=>(1+fp32_u)^a*(INR count*alpha)) ltac:(intros r R;apply Terms;exact R)) as Fold.
 rewrite !policy_sum_scale,policy_sum_const in Fold.
 assert (Pow:(1+fp32_u)^(a+n)=(1+fp32_u)^n*(1+fp32_u)^a) by (rewrite pow_add;ring).
 assert (PowL:(1-fp32_u)^(a+n)=(1-fp32_u)^n*(1-fp32_u)^a) by (rewrite pow_add;ring).
 assert (Count:INR (S n*count)=INR (S n)*INR count) by apply mult_INR.
 assert (Sum:policy_sum (S n) (fun r=>(1+fp32_u)^a*(kh*E r)+(1+fp32_u)^a*(INR count*alpha))=
  (1+fp32_u)^a*(kh*policy_sum (S n) E+INR (S n)*(INR count*alpha))).
 { rewrite policy_sum_plus,!policy_sum_scale,policy_sum_const;ring. }
 rewrite Sum in Fold.
 assert (Premise:(1+fp32_u)^n*((1+fp32_u)^a*(kh*policy_sum (S n) E+INR (S n)*(INR count*alpha)))<=policy_overflow).
 { eapply Rle_trans;[|exact Bound].
   rewrite Pow,Count.
   assert (kh*policy_sum (S n) E<=kh*(INR (S n)*INR count*emax)) by (apply Rmult_le_compat_l;[lra|rewrite Count in Mass;lra]).
   assert (0<=(1+fp32_u)^n*(1+fp32_u)^a) by nra.
   replace ((1+fp32_u)^n*((1+fp32_u)^a*(kh*policy_sum (S n) E+INR (S n)*(INR count*alpha)))) with
    ((1+fp32_u)^n*(1+fp32_u)^a*(kh*policy_sum (S n) E+INR (S n)*(INR count*alpha))) by ring.
   replace ((1+fp32_u)^n*(1+fp32_u)^a*(INR (S n)*INR count*(kh*emax+alpha))) with
    ((1+fp32_u)^n*(1+fp32_u)^a*(kh*(INR (S n)*INR count*emax)+INR (S n)*(INR count*alpha))) by ring.
   apply Rmult_le_compat_l;lra. }
 specialize (Fold Premise).
 eapply policy_word_weaken;[exact Fold| | |].
 - split;[|rewrite PowL;right;ring].
   apply Rmult_le_pos;[apply pow_le;lra|apply Rmult_le_pos;lra].
 - rewrite Pow;right;ring.
 - rewrite Pow,Count;right;ring.
Qed.

(** ** The tree of sums *)
Definition mse_leaf Rg P L (e:nat->R) m s := e (mse_index Rg P L (m/P) (s/L) (m mod P) (s mod L)).
Definition mse_leaves Rg P L (e:nat->R) m := policy_sum (Rg*L) (mse_leaf Rg P L e m).
Definition mse_level1 Rg P L R1 W1 e c := policy_sum R1 (fun r=>mse_leaves Rg P L e (r*W1+c)%nat).
Definition mse_level2 Rg P L R1 W1 R2 W2 e c := policy_sum R2 (fun r=>mse_level1 Rg P L R1 W1 e (r*W2+c)%nat).
Definition mse_level3 Rg P L R1 W1 R2 W2 e := policy_sum W2 (mse_level2 Rg P L R1 W1 R2 W2 e).

Theorem mse_tree_word : forall Rg P L R1 W1 R2 W2 n1 n2 n3 n4 (p q:nat->Z) (e:nat->R) kl kh alpha emax,
 (Rg*L=S n1)%nat -> R1=S n2 -> R2=S n3 -> W2=S n4 -> W1=(R2*W2)%nat ->
 0<=kl<=kh -> 0<=alpha -> 0<=emax ->
 (forall m s,(m<R1*W1)%nat->(s<Rg*L)%nat->
   policy_word (mse_square p q (mse_index Rg P L (m/P) (s/L) (m mod P) (s mod L)))
    (kl*mse_leaf Rg P L e m s) (kh*mse_leaf Rg P L e m s) alpha /\ 0<=mse_leaf Rg P L e m s<=emax) ->
 (1+fp32_u)^(n1+n2+n3+n4)*(INR (W2*(R2*(R1*(Rg*L))))*(kh*emax+alpha))<=policy_overflow ->
 policy_word (mse_total Rg P L R1 W1 R2 W2 p q)
  ((1-fp32_u)^(n1+n2+n3+n4)*(kl*mse_level3 Rg P L R1 W1 R2 W2 e))
  ((1+fp32_u)^(n1+n2+n3+n4)*(kh*mse_level3 Rg P L R1 W1 R2 W2 e))
  ((1+fp32_u)^(n1+n2+n3+n4)*(INR (W2*(R2*(R1*(Rg*L))))*alpha)).
Proof.
 intros Rg P L R1 W1 R2 W2 n1 n2 n3 n4 p q e kl kh alpha emax H1 H2 H3 H4 H5 K A M Leaves Bound.
 pose proof policy_u_range as U;subst R1 R2 W2.
 assert (Mono:forall a,(a<=n1+n2+n3+n4)%nat->forall c,(c<=(S n4)*((S n3)*((S n2)*(Rg*L))))%nat->
  (1+fp32_u)^a*(INR c*(kh*emax+alpha))<=policy_overflow).
 { intros a Ha c Hc;eapply Rle_trans;[|exact Bound].
   pose proof (policy_pow_monotone fp32_u a (n1+n2+n3+n4) ltac:(lra) Ha).
   pose proof (le_INR _ _ Hc);pose proof (pos_INR c).
   assert (0<=kh*emax+alpha) by nra.
   apply Rmult_le_compat;[apply pow_le;lra|nra|lra|apply Rmult_le_compat_r;lra]. }
 assert (Counts:(1<=(S n3)*((S n2)*(Rg*L)))%nat /\ (1<=(S n4))%nat) by (subst;split;nia).
 (* level 0: partials *)
 assert (Level0:forall m,(m<(S n2)*W1)%nat->
  policy_word (mse_partial Rg P L p q m) ((1-fp32_u)^(0+n1)*(kl*mse_leaves Rg P L e m))
   ((1+fp32_u)^(0+n1)*(kh*mse_leaves Rg P L e m)) ((1+fp32_u)^(0+n1)*(INR (S n1*1)*alpha)) /\
  0<=mse_leaves Rg P L e m<=INR (S n1*1)*emax).
 { intros m Hm;unfold mse_partial,mse_leaves;rewrite H1.
   apply (mse_level n1 0 1 _ (mse_leaf Rg P L e m));[exact K|exact A|exact M| |].
   - intros s Hs;destruct (Leaves m s Hm ltac:(lia)) as [W Range].
     cbn [pow INR];rewrite !Rmult_1_l;split;[exact W|lra].
   - apply Mono;[lia|rewrite <-H1;subst;nia]. }
 (* level 1 *)
 assert (Level1:forall c,(c<W1)%nat->
  policy_word (mse_sum1 Rg P L (S n2) W1 p q c) ((1-fp32_u)^(0+n1+n2)*(kl*mse_level1 Rg P L (S n2) W1 e c))
   ((1+fp32_u)^(0+n1+n2)*(kh*mse_level1 Rg P L (S n2) W1 e c)) ((1+fp32_u)^(0+n1+n2)*(INR (S n2*(S n1*1))*alpha)) /\
  0<=mse_level1 Rg P L (S n2) W1 e c<=INR (S n2*(S n1*1))*emax).
 { intros c Hc;unfold mse_sum1,mse_column,mse_level1.
   apply (mse_level n2 (0+n1) (S n1*1) _ (fun r=>mse_leaves Rg P L e (r*W1+c)%nat));[exact K|exact A|exact M| |].
   - intros r Hr;apply Level0;nia.
   - apply Mono;[lia|rewrite <-H1;subst;nia]. }
 (* level 2 *)
 assert (Level2:forall c,(c<(S n4))%nat->
  policy_word (mse_sum2 Rg P L (S n2) W1 (S n3) (S n4) p q c) ((1-fp32_u)^(0+n1+n2+n3)*(kl*mse_level2 Rg P L (S n2) W1 (S n3) (S n4) e c))
   ((1+fp32_u)^(0+n1+n2+n3)*(kh*mse_level2 Rg P L (S n2) W1 (S n3) (S n4) e c))
   ((1+fp32_u)^(0+n1+n2+n3)*(INR (S n3*(S n2*(S n1*1)))*alpha)) /\
  0<=mse_level2 Rg P L (S n2) W1 (S n3) (S n4) e c<=INR (S n3*(S n2*(S n1*1)))*emax).
 { intros c Hc;unfold mse_sum2,mse_column,mse_level2;fold (mse_column (S n2) W1 (mse_partial Rg P L p q));
    fold (mse_sum1 Rg P L (S n2) W1 p q).
   apply (mse_level n3 (0+n1+n2) (S n2*(S n1*1)) _ (fun r=>mse_level1 Rg P L (S n2) W1 e (r*(S n4)+c)%nat));
    [exact K|exact A|exact M| |].
   - intros r Hr;apply Level1;rewrite H5;nia.
   - apply Mono;[lia|rewrite <-H1;subst;nia]. }
 (* the mean-stage fold *)
 unfold mse_total,mse_level3.
 destruct (mse_level n4 (0+n1+n2+n3) (S n3*(S n2*(S n1*1))) _ (mse_level2 Rg P L (S n2) W1 (S n3) (S n4) e) kl kh alpha emax K A M
  ltac:(intros c Hc;apply Level2;exact Hc) ltac:(apply Mono;[lia|rewrite <-H1;subst;nia])) as [Word _].
 replace (0+n1+n2+n3+n4)%nat with (n1+n2+n3+n4)%nat in Word by lia.
 replace (S n4*(S n3*(S n2*(S n1*1))))%nat with (S n4*(S n3*(S n2*(Rg*L))))%nat in Word by (rewrite H1;lia).
 exact Word.
Qed.

(** ** The tree visits every element once *)
Lemma mse_divmod : forall a b c,(c<b)%nat -> ((a*b+c)/b=a)%nat /\ ((a*b+c) mod b=c)%nat.
Proof.
 intros a b c C;split.
 - rewrite Nat.div_add_l by lia;rewrite Nat.div_small by exact C;lia.
 - rewrite Nat.add_comm,Nat.Div0.mod_add;apply Nat.mod_small;exact C.
Qed.
Lemma mse_leaves_split : forall Rg P L (e:nat->R) g j,(0<L)%nat -> (j<P)%nat ->
 mse_leaves Rg P L e (g*P+j)%nat=policy_sum Rg (fun r=>policy_sum L (fun k=>e (mse_index Rg P L g r j k))).
Proof.
 intros Rg P L e g j Lanes J;unfold mse_leaves,mse_leaf.
 destruct (mse_divmod g P j J) as [G0 J0];rewrite G0,J0.
 rewrite policy_sum_split;apply policy_sum_ext;intros r _;apply policy_sum_ext;intros k K.
 destruct (mse_divmod r L k K) as [R0 K0];rewrite R0,K0;reflexivity.
Qed.
Theorem mse_reindex : forall G Rg P L R1 W1 R2 W2 (e:nat->R),(0<L)%nat -> (0<P)%nat ->
 (G*P=R1*W1)%nat -> W1=(R2*W2)%nat ->
 mse_level3 Rg P L R1 W1 R2 W2 e=policy_sum (mse_count G Rg P L) e.
Proof.
 intros G Rg P L R1 W1 R2 W2 e Lanes Packets Total Width.
 set (h:=mse_leaves Rg P L e).
 assert (Tree:mse_level3 Rg P L R1 W1 R2 W2 e=policy_sum (R1*W1) h).
 { unfold mse_level3,mse_level2,mse_level1;fold h.
   rewrite policy_sum_split.
   transitivity (policy_sum W2 (fun c=>policy_sum R1 (fun r1=>policy_sum R2 (fun r2=>h (r1*W1+(r2*W2+c))%nat)))).
   - apply policy_sum_ext;intros c _.
     rewrite (policy_sum_swap R2 R1 (fun r2 r1=>h (r1*W1+(r2*W2+c))%nat)).
     apply policy_sum_ext;intros r1 _;apply policy_sum_ext;intros r2 _;f_equal;lia.
   - rewrite (policy_sum_swap W2 R1 (fun c r1=>policy_sum R2 (fun r2=>h (r1*W1+(r2*W2+c))%nat))).
     apply policy_sum_ext;intros r1 _;rewrite Width,policy_sum_split.
     rewrite (policy_sum_swap W2 R2 (fun c r2=>h (r1*(R2*W2)+(r2*W2+c))%nat));reflexivity. }
 rewrite Tree,<-Total,policy_sum_split.
 unfold mse_count;rewrite policy_sum_split.
 apply policy_sum_ext;intros g _.
 transitivity (policy_sum P (fun j=>policy_sum Rg (fun r=>policy_sum L (fun k=>e (mse_index Rg P L g r j k))))).
 - apply policy_sum_ext;intros j J;unfold h;apply mse_leaves_split;assumption.
 - rewrite (policy_sum_swap P Rg (fun j r=>policy_sum L (fun k=>e (mse_index Rg P L g r j k)))).
   rewrite policy_sum_split;apply policy_sum_ext;intros r _.
   rewrite policy_sum_split;apply policy_sum_ext;intros j _;apply policy_sum_ext;intros k _.
   unfold mse_index;f_equal;lia.
Qed.
Lemma mse_leaf_index : forall G Rg P L m s,(m<G*P)%nat -> (s<Rg*L)%nat -> (0<L)%nat -> (0<P)%nat ->
 (mse_index Rg P L (m/P) (s/L) (m mod P) (s mod L)<mse_count G Rg P L)%nat.
Proof.
 intros G Rg P L m s M S Lanes Packets;unfold mse_index,mse_count.
 assert (m/P<G)%nat by (apply Nat.Div0.div_lt_upper_bound;nia).
 assert (s/L<Rg)%nat by (apply Nat.Div0.div_lt_upper_bound;nia).
 pose proof (Nat.mod_upper_bound m P ltac:(lia));pose proof (Nat.mod_upper_bound s L ltac:(lia)).
 assert ((m mod P)*L+s mod L<P*L)%nat by nia.
 assert ((s/L)*(P*L)+(m mod P)*L+s mod L<Rg*(P*L))%nat by nia.
 nia.
Qed.

(** ** The original tree [(128, 256, 8192, 4, 128, 8192, 64, 128)] *)
Definition mse_original_divisor : Z := 1317011456.
Lemma mse_original_divisor_value : policy_finite mse_original_divisor /\
 fp32_word_real mse_original_divisor=bpow radix2 30.
Proof.
 split;[split;[unfold floating_raw_valid,mse_original_divisor;cbn;lia|]|].
 - destruct (fp32_positive_reference 1317011456 ltac:(lia)) as [F _];exact F.
 - unfold mse_original_divisor,fp32_word_real;rewrite <-compute_decode_real;cbn -[bpow IZR];unfold F2R;cbn [Fnum Fexp].
   change (bpow radix2 30) with 1073741824;change (bpow radix2 7) with 128;lra.
Qed.
Lemma mse_inr : forall n z,Z.of_nat n=z -> INR n=IZR z.
Proof. intros n z Value;rewrite INR_IZR_INZ,Value;reflexivity. Qed.
Lemma mse_original_count : INR (mse_count 128 256 8192 4)=1073741824 /\
 INR (S 127*(S 63*(S 127*(256*4))))=1073741824.
Proof.
 unfold mse_count;rewrite !mult_INR.
 rewrite (mse_inr 128 128 eq_refl),(mse_inr 256 256 eq_refl),(mse_inr 8192 8192 eq_refl),(mse_inr 4 4 eq_refl),
  (mse_inr 64 64 eq_refl).
 split;lra.
Qed.
Lemma mse_original_gamma : forall n,(n<=1343)%nat ->
 (1+fp32_u)^n<=2 /\ (1+fp32_u)^n-1<=INR n*fp32_u/(1-INR n*fp32_u).
Proof.
 intros n N;pose proof policy_u_range as U.
 pose proof (le_INR n 1343 N) as NI;rewrite (mse_inr 1343 1343 eq_refl) in NI;pose proof (pos_INR n).
 rewrite fp32_u_value in *.
 assert (Small:INR n*/16777216<1) by lra.
 pose proof (policy_gamma_bound (/16777216) n ltac:(lra) Small) as Gamma.
 split;[|exact Gamma].
 assert (INR n*/16777216/(1-INR n*/16777216)<=1).
 { unfold Rdiv;apply Rmult_le_reg_r with (1-INR n*/16777216);[lra|].
   rewrite Rmult_assoc,Rinv_l by lra;lra. }
 lra.
Qed.
Definition mse_square_limit : R := 4835703278458516698824704.
Lemma mse_original_square : forall p q i,policy_finite (p i) -> policy_finite (q i) ->
 Rabs (fp32_word_real (p i)-fp32_word_real (q i))<=1099511627776 ->
 policy_finite (mse_square p q i) /\ 0<=fp32_word_real (mse_square p q i)<=mse_square_limit.
Proof.
 intros p q i P Q D.
 pose proof policy_u_range as U.
 destruct (mse_square_word p q i P Q D) as [F [_ [_ [Range Pos]]]].
 split;[exact F|split;[exact Pos|]].
 set (Dv:=fp32_word_real (p i)-fp32_word_real (q i)) in *.
 assert (Dv^2<=1099511627776^2) by (rewrite <-(pow2_abs Dv);apply pow_incr;split;[apply Rabs_pos|exact D]).
 destruct (mse_original_gamma 3 ltac:(lia)) as [G3 _].
 assert (0<=Dv^2) by apply pow2_ge_0.
 assert ((1+fp32_u)^3*Dv^2<=2*1099511627776^2) by (apply Rmult_le_compat;[apply pow_le;lra|lra|lra|lra]).
 unfold mse_square_limit;rewrite policy_tiny_value in Range;lra.
Qed.
Lemma mse_original_overflow :
 (1+fp32_u)^(1023+127+63+127)*(INR (S 127*(S 63*(S 127*(256*4))))*(1*mse_square_limit+0))<=policy_overflow.
Proof.
 replace (1023+127+63+127)%nat with 1340%nat by reflexivity.
 rewrite (proj2 mse_original_count).
 destruct (mse_original_gamma 1340 ltac:(lia)) as [G _].
 set (g:=(1+fp32_u)^1340) in *;clearbody g.
 unfold mse_square_limit,policy_overflow;lra.
Qed.
Lemma mse_original_gap : forall g h Q S,1<=g -> h<=1 -> 1-h<=g-1 -> 0<=Q -> h*Q<=S<=g*Q ->
 Rabs (S-Q)<=(g-1)*Q.
Proof.
 intros g h Q S G H Gap Pos [Lo Hi];apply Rabs_le;split.
 - assert ((1-h)*Q<=(g-1)*Q) by (apply Rmult_le_compat_r;lra);nra.
 - nra.
Qed.

(** The written policy, proved: the tree sum is within [gamma_1340] of the exact
    sum of the rounded squares, [gamma_1340 <= 1340u/(1-1340u) < 7.99e-5], and the
    division by [2^30] is exact unless the quotient is subnormal. *)
Theorem mse_tree_sum_bound : forall p q,
 (forall i,(i<mse_count 128 256 8192 4)%nat->policy_finite (p i) /\ policy_finite (q i) /\
   Rabs (fp32_word_real (p i)-fp32_word_real (q i))<=1099511627776) ->
 policy_finite (mse_total 256 8192 4 128 8192 64 128 p q) /\
 Rabs (fp32_word_real (mse_total 256 8192 4 128 8192 64 128 p q)-
   policy_sum (mse_count 128 256 8192 4) (fun i=>fp32_word_real (mse_square p q i)))<=
  ((1+fp32_u)^1340-1)*policy_sum (mse_count 128 256 8192 4) (fun i=>fp32_word_real (mse_square p q i)) /\
 (1+fp32_u)^1340-1<=1340*fp32_u/(1-1340*fp32_u)<799/10000000 /\
 policy_finite (mse_output 256 8192 4 128 8192 64 128 p q mse_original_divisor) /\
 Rabs (fp32_word_real (mse_output 256 8192 4 128 8192 64 128 p q mse_original_divisor)-
   fp32_word_real (mse_total 256 8192 4 128 8192 64 128 p q)/bpow radix2 30)<=policy_tiny.
Proof.
 intros p q Inputs.
 pose proof policy_u_range as U.
 set (e:=fun i=>fp32_word_real (mse_square p q i)).
 assert (Leaf:forall m s,(m<128*8192)%nat->(s<256*4)%nat->
  policy_word (mse_square p q (mse_index 256 8192 4 (m/8192) (s/4) (m mod 8192) (s mod 4)))
   (1*mse_leaf 256 8192 4 e m s) (1*mse_leaf 256 8192 4 e m s) 0 /\
  0<=mse_leaf 256 8192 4 e m s<=mse_square_limit).
 { intros m s M S.
   pose proof (mse_leaf_index 128 256 8192 4 m s M S ltac:(lia) ltac:(apply Nat.ltb_lt;reflexivity)) as I.
   destruct (Inputs _ I) as [PF [QF D]].
   destruct (mse_original_square p q _ PF QF D) as [F Range].
   unfold mse_leaf,e;rewrite Rmult_1_l.
   split;[apply policy_word_exact;[exact F|apply Range]|exact Range]. }
 pose proof (mse_tree_word 256 8192 4 128 8192 64 128 1023 127 63 127 p q e 1 1 0 mse_square_limit
  eq_refl eq_refl eq_refl eq_refl ltac:(reflexivity) ltac:(lra) ltac:(lra) ltac:(unfold mse_square_limit;lra) Leaf
  mse_original_overflow) as Tree.
 replace (1023+127+63+127)%nat with 1340%nat in Tree by reflexivity.
 rewrite (mse_reindex 128 256 8192 4 128 8192 64 128 e ltac:(lia) ltac:(apply Nat.ltb_lt;reflexivity) eq_refl ltac:(reflexivity)) in Tree.
 destruct Tree as [TF [_ [_ [Range TP]]]].
 fold e.
 set (Q:=policy_sum (mse_count 128 256 8192 4) e) in *.
 assert (QRange:0<=Q<=1073741824*mse_square_limit).
 { rewrite <-(proj1 mse_original_count);unfold Q;split;[apply policy_sum_nonneg|apply policy_sum_bounded];
    intros i I;destruct (Inputs i I) as [PF [QF D]];apply (mse_original_square p q i PF QF D). }
 pose proof (policy_pow_bernoulli fp32_u 1340 ltac:(clear - U;lra)) as Up.
 pose proof (policy_pow_lower fp32_u 1340 ltac:(clear - U;lra)) as Down.
 pose proof (policy_pow_lower_range fp32_u 1340 ltac:(clear - U;lra)) as DownRange.
 destruct (mse_original_gamma 1340 ltac:(lia)) as [G1340 Gamma].
 rewrite (mse_inr 1340 1340 eq_refl) in Up,Down,Gamma.
 rewrite !Rmult_0_r,!Rmult_1_l,Rplus_0_r,Rminus_0_r in Range.
 set (g:=(1+fp32_u)^1340) in *;set (h:=(1-fp32_u)^1340) in *;clearbody g h.
 destruct mse_original_divisor_value as [DF DV].
 assert (TotalBound:Rabs (fp32_word_real (mse_total 256 8192 4 128 8192 64 128 p q))<=policy_overflow).
 { rewrite Rabs_pos_eq by lra.
   assert (g*Q<=2*(1073741824*mse_square_limit)) by (apply Rmult_le_compat;lra).
   unfold mse_square_limit,policy_overflow in *;lra. }
 destruct (policy_divide_power_two _ _ 30 TF DF DV ltac:(lia) TotalBound) as [OF OE].
 split;[exact TF|split;[apply mse_original_gap with h;lra|split;[split;[exact Gamma|]|split;[exact OF|exact OE]]]].
 rewrite fp32_u_value;unfold Rdiv;apply Rmult_lt_reg_r with (1-1340*/16777216);[lra|].
 rewrite Rmult_assoc,Rinv_l by lra;lra.
Qed.

(** Against the exact real loss [mean((p - t)^2)]: the subtraction and the
    square add three roundings on every path, and square underflow an absolute
    [2^-150] per element, at most [3 * 2^-150] in the mean. *)
Lemma mse_original_mean_gap : forall g h k S Y E,1<=g -> h<=1 -> 1-h<=g-1 -> 0<=E -> 0<=k<=2 ->
 h*E-k*policy_tiny<=S<=g*E+k*policy_tiny -> Rabs (Y-S)<=policy_tiny ->
 Rabs (Y-E)<=(g-1)*E+3*policy_tiny.
Proof.
 intros g h k S Y E G H Gap Pos K [Lo Hi] YS;apply Rabs_le_inv in YS.
 pose proof policy_constants_positive as [_ [Tiny _]].
 assert (k*policy_tiny<=2*policy_tiny) by (apply Rmult_le_compat_r;lra).
 assert (0<=k*policy_tiny) by (apply Rmult_le_pos;lra).
 assert ((1-h)*E<=(g-1)*E) by (apply Rmult_le_compat_r;lra).
 apply Rabs_le;split;nra.
Qed.
Theorem mse_original_bound : forall p q,
 (forall i,(i<mse_count 128 256 8192 4)%nat->policy_finite (p i) /\ policy_finite (q i) /\
   Rabs (fp32_word_real (p i)-fp32_word_real (q i))<=1099511627776) ->
 policy_finite (mse_output 256 8192 4 128 8192 64 128 p q mse_original_divisor) /\
 Rabs (fp32_word_real (mse_output 256 8192 4 128 8192 64 128 p q mse_original_divisor)-
   policy_sum (mse_count 128 256 8192 4) (fun i=>(fp32_word_real (p i)-fp32_word_real (q i))^2)/bpow radix2 30)<=
  ((1+fp32_u)^1343-1)*
   (policy_sum (mse_count 128 256 8192 4) (fun i=>(fp32_word_real (p i)-fp32_word_real (q i))^2)/bpow radix2 30)+
  3*policy_tiny /\
 (1+fp32_u)^1343-1<=1343*fp32_u/(1-1343*fp32_u)<801/10000000.
Proof.
 intros p q Inputs.
 pose proof policy_u_range as U;pose proof policy_constants_positive as [_ [Tiny _]].
 set (e:=fun i=>(fp32_word_real (p i)-fp32_word_real (q i))^2).
 destruct (mse_original_gamma 3 ltac:(lia)) as [G3 _].
 pose proof (policy_pow_lower_range fp32_u 3 ltac:(clear - U;lra)) as L3.
 pose proof (policy_pow_ge_one fp32_u 3 ltac:(clear - U;lra)) as H3.
 assert (K3:(1-fp32_u)^3<=(1+fp32_u)^3) by lra.
 assert (Limit:forall i,(i<mse_count 128 256 8192 4)%nat->0<=e i<=1208925819614629174706176).
 { intros i I;destruct (Inputs i I) as [_ [_ D]];unfold e.
   split;[apply pow2_ge_0|].
   replace 1208925819614629174706176 with (1099511627776^2) by (cbn;ring).
   rewrite <-(pow2_abs (fp32_word_real (p i)-fp32_word_real (q i)));apply pow_incr;split;[apply Rabs_pos|exact D]. }
 assert (Leaf:forall m s,(m<128*8192)%nat->(s<256*4)%nat->
  policy_word (mse_square p q (mse_index 256 8192 4 (m/8192) (s/4) (m mod 8192) (s mod 4)))
   ((1-fp32_u)^3*mse_leaf 256 8192 4 e m s) ((1+fp32_u)^3*mse_leaf 256 8192 4 e m s) policy_tiny /\
  0<=mse_leaf 256 8192 4 e m s<=1208925819614629174706176).
 { intros m s M S.
   pose proof (mse_leaf_index 128 256 8192 4 m s M S ltac:(lia) ltac:(apply Nat.ltb_lt;reflexivity)) as I.
   destruct (Inputs _ I) as [PF [QF D]].
   split;[exact (mse_square_word p q _ PF QF D)|exact (Limit _ I)]. }
 assert (Overflow:(1+fp32_u)^(1023+127+63+127)*(INR (S 127*(S 63*(S 127*(256*4))))*
   ((1+fp32_u)^3*1208925819614629174706176+policy_tiny))<=policy_overflow).
 { replace (1023+127+63+127)%nat with 1340%nat by reflexivity.
   rewrite (proj2 mse_original_count).
   destruct (mse_original_gamma 1340 ltac:(lia)) as [G _].
   pose proof (policy_pow_ge_one fp32_u 1340 ltac:(clear - U;lra)) as G1.
   set (g:=(1+fp32_u)^1340) in *;set (c:=(1+fp32_u)^3) in *;clearbody g c.
   assert (c*1208925819614629174706176+policy_tiny<=3*1208925819614629174706176)
    by (rewrite policy_tiny_value in *;lra).
   assert (0<=c*1208925819614629174706176+policy_tiny) by nra.
   assert (g*(1073741824*(c*1208925819614629174706176+policy_tiny))<=2*(1073741824*(3*1208925819614629174706176)))
    by (apply Rmult_le_compat;nra).
   unfold policy_overflow;lra. }
 pose proof (mse_tree_word 256 8192 4 128 8192 64 128 1023 127 63 127 p q e ((1-fp32_u)^3) ((1+fp32_u)^3)
  policy_tiny 1208925819614629174706176 eq_refl eq_refl eq_refl eq_refl ltac:(reflexivity) ltac:(clear - L3 K3;lra)
  ltac:(clear - Tiny;lra) ltac:(clear;lra) Leaf Overflow) as Tree.
 clear Overflow.
 replace (1023+127+63+127)%nat with 1340%nat in Tree by reflexivity.
 rewrite (mse_reindex 128 256 8192 4 128 8192 64 128 e ltac:(lia) ltac:(apply Nat.ltb_lt;reflexivity) eq_refl
  ltac:(reflexivity)) in Tree.
 destruct Tree as [TF [_ [_ [Range TP]]]].
 set (ED:=policy_sum (mse_count 128 256 8192 4) e) in *.
 assert (EDRange:0<=ED<=1073741824*1208925819614629174706176).
 { rewrite <-(proj1 mse_original_count);unfold ED;split;[apply policy_sum_nonneg|apply policy_sum_bounded];
    intros i I;apply (Limit i I). }
 rewrite (proj2 mse_original_count) in Range.
 assert (PowH:(1+fp32_u)^1340*((1+fp32_u)^3*ED)=(1+fp32_u)^1343*ED) by (rewrite <-Rmult_assoc,<-pow_add;reflexivity).
 assert (PowL:(1-fp32_u)^1340*((1-fp32_u)^3*ED)=(1-fp32_u)^1343*ED) by (rewrite <-Rmult_assoc,<-pow_add;reflexivity).
 rewrite PowH,PowL in Range;clear PowH PowL.
 pose proof (policy_pow_bernoulli fp32_u 1343 ltac:(clear - U;lra)) as Up.
 pose proof (policy_pow_lower fp32_u 1343 ltac:(clear - U;lra)) as Down.
 pose proof (policy_pow_lower_range fp32_u 1343 ltac:(clear - U;lra)) as DownRange.
 destruct (mse_original_gamma 1343 ltac:(lia)) as [G1343 Gamma].
 destruct (mse_original_gamma 1340 ltac:(lia)) as [G1340 _].
 pose proof (policy_pow_ge_one fp32_u 1340 ltac:(clear - U;lra)) as K1.
 rewrite (mse_inr 1343 1343 eq_refl) in Up,Down,Gamma.
 set (g:=(1+fp32_u)^1343) in *;set (h:=(1-fp32_u)^1343) in *;set (k:=(1+fp32_u)^1340) in *;clearbody g h k.
 destruct mse_original_divisor_value as [DF DV].
 assert (TotalBound:Rabs (fp32_word_real (mse_total 256 8192 4 128 8192 64 128 p q))<=policy_overflow).
 { rewrite Rabs_pos_eq by lra.
   assert (g*ED<=2*(1073741824*1208925819614629174706176)) by (apply Rmult_le_compat;lra).
   assert (k*(1073741824*policy_tiny)<=2*(1073741824*policy_tiny)) by (apply Rmult_le_compat_r;[nra|lra]).
   unfold policy_overflow;rewrite policy_tiny_value in *;lra. }
 destruct (policy_divide_power_two _ _ 30 TF DF DV ltac:(lia) TotalBound) as [OF OE].
 split;[exact OF|split].
 - set (Y:=fp32_word_real (mse_output 256 8192 4 128 8192 64 128 p q mse_original_divisor)) in *.
   set (S:=fp32_word_real (mse_total 256 8192 4 128 8192 64 128 p q)) in *.
   change (bpow radix2 30) with 1073741824 in *.
   refine (mse_original_mean_gap g h k (S/1073741824) Y (ED/1073741824) _ _ _ _ _ _ OE).
   + lra.
   + lra.
   + lra.
   + unfold Rdiv;apply Rmult_le_pos;lra.
   + lra.
   + destruct Range as [Lo Hi].
     assert (Scale:0</1073741824) by lra.
     replace (h*(ED/1073741824)-k*policy_tiny) with ((h*ED-k*(1073741824*policy_tiny))*/1073741824) by (field;lra).
     replace (g*(ED/1073741824)+k*policy_tiny) with ((g*ED+k*(1073741824*policy_tiny))*/1073741824) by (field;lra).
     unfold Rdiv;split;apply Rmult_le_compat_r;lra.
 - split;[exact Gamma|].
   rewrite fp32_u_value;unfold Rdiv;apply Rmult_lt_reg_r with (1-1343*/16777216);[lra|].
   rewrite Rmult_assoc,Rinv_l by lra;lra.
Qed.


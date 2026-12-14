(** * Numerical-policy library (#486): perturbation of normalizations, and their stages.

    A group is [n] members [f j], [j < n], with
    - [policy_mean n f = sum f / n];
    - [policy_variance n f = sum (f j - mean)^2 / n] (the biased variance of batch, group, instance and layer norm);
    - [policy_scale eps n f = sqrt (variance + eps)];
    - [policy_rms n e = sqrt (sum e^2 / n)].

    A normalized value is [policy_norm_value eps na a nb b x = (x - mean na a) / scale eps nb b]: its mean group
    [a] and its scale group [b] may differ, and [x] need not be a member of either.

    (a) Perturbation.
    - [policy_normalize_core]: for any [S, S' > 0],
      [|(x' - m')/S' - (x - m)/S| <= (|x' - x| + |m' - m| + |(x' - m')/S'| |S' - S|) / S].
      This is where the conditioning enters, for input perturbation and statistic rounding alike.
    - [policy_mean_perturbation]: [|f' j - f j| <= e j] on the group gives [|mean f' - mean f| <= mean e].
    - [policy_scale_perturbation]: under the same envelope and [0 <= eps], [|scale f' - scale f| <= rms e].
      It is a Minkowski step through [policy_sum_cauchy_schwarz]: it does not grow with [1/sigma].
    - [policy_normalize_perturbation]: with envelopes [e] of the element, [ea] of the mean group and [eb] of the
      scale group,
      [|N' - N| <= (e + mean ea + |N'| rms eb) / Rmax (S' - rms eb) (sqrt eps)],
      where [N'] and [S'] are the normalized value and the scale of the computed (perturbed) input. The gain is
      [1/S], and [S >= Rmax (S' - rms eb) (sqrt eps)]: the computed statistics bound it, and [eps] bounds it
      uniformly.
    - [policy_normalize_uniform]: for a member of one group, [|N'| <= sqrt n] ([policy_normalized_member]), so
      [|N' - N| <= (2 + sqrt n) emax / sqrt eps] for every input within [emax].

    (b) Stages for [policy_chain_error] (PolicyTransport.v). A grouping ([policy_grouping]) gives each index [i]
    its group [policy_group_of i] and the members [policy_group_member g j], [j < policy_group_size]. The
    grouping needs no property: an index need not be a member of its own group.
    - [policy_norm_stage eps ga gb gamma beta x] has the exact map
      [v |-> gamma i (v i - mean_ga v)/scale_gb v + beta i] and the carry [|gamma i|] times the bound of
      [policy_normalize_perturbation], evaluated at the computed input [x] ([policy_norm_stage_carries]).
    - [policy_norm_budget_stage]: a stage result within [B] of the exact normalization of its computed input
      carries [T E + B] ([policy_budget_stage]).
    - [policy_batch_norm_eval_stage]: batch norm with running statistics, the affine map with carry
      [|gamma c| E i / sqrt (rv c + eps)].
    - [policy_center_stage]: [v i - mean_g v], with carry [E i + mean_g E].

    (c) Groupings of a row-major [N, C, P] tensor ([P] the product of the normalized trailing dims):
    - batch norm in training mode: [policy_batch_norm_grouping N C P], group [c] over [(b, p)];
    - instance norm: [policy_contiguous P], group [(b, c)];
    - group norm with [Cg] channels per group: [policy_contiguous (Cg * P)], group [(b, g)];
    - layer norm over the trailing [M] words: [policy_contiguous M].

    [policy_contiguous_member] and [policy_batch_norm_member] show that every index of the tensor is a member of
    its own group. [policy_center_after_norm] is the identity [BN(v) - mean_s BN(v) = gamma (v - mean_s v)/S_c]
    for a slice [s] inside the group (a norm followed by a mean subtraction). [policy_norm_shift] shows that a
    per-group constant (a convolution bias) cancels. *)
From Stdlib Require Import Reals.Reals Lia Lra Psatz Arith.PeanoNat.
From Kcert.Spec.numerics Require Import PolicySums PolicyTransport.
Open Scope R_scope.

(** ** Group statistics *)
Definition policy_mean (n:nat) (f:nat->R) : R := policy_sum n f/INR n.
Definition policy_variance (n:nat) (f:nat->R) : R :=
 policy_sum n (fun j=>(f j-policy_mean n f)*(f j-policy_mean n f))/INR n.
Definition policy_scale (eps:R) (n:nat) (f:nat->R) : R := sqrt (policy_variance n f+eps).
Definition policy_rms (n:nat) (e:nat->R) : R := sqrt (policy_sum n (fun j=>e j*e j)/INR n).
Definition policy_norm_value (eps:R) (na:nat) (a:nat->R) (nb:nat) (b:nat->R) (x:R) : R :=
 (x-policy_mean na a)/policy_scale eps nb b.

Lemma policy_group_count : forall n,(0<n)%nat -> 0<INR n.
Proof. intros n N;apply lt_0_INR;exact N. Qed.
Lemma policy_group_sum_minus : forall n f g,policy_sum n (fun j=>f j-g j)=policy_sum n f-policy_sum n g.
Proof. induction n as [|n IH];intros f g;cbn;[ring|rewrite IH;ring]. Qed.
Lemma policy_group_sum_abs : forall n f,Rabs (policy_sum n f)<=policy_sum n (fun j=>Rabs (f j)).
Proof.
 induction n as [|n IH];intros f;cbn;[rewrite Rabs_R0;lra|].
 pose proof (Rabs_triang (policy_sum n f) (f n));pose proof (IH f);lra.
Qed.
Lemma policy_group_sum_envelope : forall n f e,(forall j,(j<n)%nat -> Rabs (f j)<=e j) -> Rabs (policy_sum n f)<=policy_sum n e.
Proof.
 intros n f e Bound;pose proof (policy_group_sum_abs n f);pose proof (policy_sum_le n (fun j=>Rabs (f j)) e Bound);lra.
Qed.
Lemma policy_group_square_nonneg : forall a,0<=a*a.
Proof. intros a;nra. Qed.
Lemma policy_group_squares_nonneg : forall n f,0<=policy_sum n (fun j=>f j*f j).
Proof. intros n f;apply policy_sum_nonneg;intros;apply policy_group_square_nonneg. Qed.
Lemma policy_mean_minus : forall n f g,policy_mean n f-policy_mean n g=policy_mean n (fun j=>f j-g j).
Proof. intros n f g;unfold policy_mean;rewrite policy_group_sum_minus;unfold Rdiv;ring. Qed.
Lemma policy_mean_const : forall n c,(0<n)%nat -> policy_mean n (fun _=>c)=c.
Proof. intros n c N;unfold policy_mean;rewrite policy_sum_const;pose proof (policy_group_count n N);field;lra. Qed.
Lemma policy_mean_ext : forall n f g,(forall j,(j<n)%nat -> f j=g j) -> policy_mean n f=policy_mean n g.
Proof. intros n f g Same;unfold policy_mean;rewrite (policy_sum_ext n f g Same);reflexivity. Qed.
Lemma policy_mean_affine : forall n f c d,(0<n)%nat -> policy_mean n (fun j=>c*f j+d)=c*policy_mean n f+d.
Proof.
 intros n f c d N;unfold policy_mean;rewrite policy_sum_plus,policy_sum_scale,policy_sum_const.
 pose proof (policy_group_count n N);field;lra.
Qed.
Lemma policy_mean_bounded : forall n e c,(0<n)%nat -> (forall j,(j<n)%nat -> e j<=c) -> policy_mean n e<=c.
Proof.
 intros n e c N Bound;unfold policy_mean;pose proof (policy_group_count n N).
 pose proof (policy_sum_bounded n e c Bound);apply (Rmult_le_reg_r (INR n));[lra|].
 unfold Rdiv;rewrite Rmult_assoc,Rinv_l by lra;lra.
Qed.
Lemma policy_variance_nonneg : forall n f,(0<n)%nat -> 0<=policy_variance n f.
Proof.
 intros n f N;unfold policy_variance;pose proof (policy_group_count n N).
 apply Rmult_le_pos;[apply policy_group_squares_nonneg|left;apply Rinv_0_lt_compat;lra].
Qed.
Lemma policy_scale_lower : forall eps n f,(0<n)%nat -> 0<=eps -> sqrt eps<=policy_scale eps n f.
Proof. intros eps n f N E;apply sqrt_le_1_alt;pose proof (policy_variance_nonneg n f N);lra. Qed.
Lemma policy_scale_positive : forall eps n f,(0<n)%nat -> 0<eps -> 0<policy_scale eps n f.
Proof.
 intros eps n f N E;pose proof (policy_scale_lower eps n f N ltac:(lra));pose proof (sqrt_lt_R0 eps E);lra.
Qed.
Lemma policy_scale_square : forall eps n f,(0<n)%nat -> 0<=eps -> policy_scale eps n f*policy_scale eps n f=policy_variance n f+eps.
Proof. intros eps n f N E;unfold policy_scale;apply sqrt_sqrt;pose proof (policy_variance_nonneg n f N);lra. Qed.
Lemma policy_rms_nonneg : forall n e,0<=policy_rms n e.
Proof. intros;apply sqrt_pos. Qed.
Lemma policy_rms_bounded : forall n e c,(0<n)%nat -> (forall j,(j<n)%nat -> 0<=e j<=c) -> policy_rms n e<=c.
Proof.
 intros n e c N Bound;unfold policy_rms.
 assert (C0:0<=c) by (destruct (Bound O N);lra).
 rewrite <-(sqrt_square c C0);apply sqrt_le_1_alt.
 apply (policy_mean_bounded n (fun j=>e j*e j) (c*c) N);intros j J;destruct (Bound j J);nra.
Qed.
Lemma policy_rms_le : forall n d e,(forall j,(j<n)%nat -> Rabs (d j)<=e j) ->
 sqrt (policy_sum n (fun j=>d j*d j)/INR n)<=policy_rms n e.
Proof.
 intros n d e Bound;unfold policy_rms;apply sqrt_le_1_alt.
 unfold Rdiv;apply Rmult_le_compat_r;[destruct n;[cbn;rewrite Rinv_0;lra|left;apply Rinv_0_lt_compat,policy_group_count;lia]|].
 apply policy_sum_le;intros j J;pose proof (Bound j J);pose proof (Rabs_pos (d j)).
 pose proof (Rsqr_abs (d j)) as Q;unfold Rsqr in Q;nra.
Qed.

(** ** Cauchy-Schwarz over finite sums *)
Lemma policy_group_quadratic : forall n a b t,policy_sum n (fun j=>(a j*t-b j)*(a j*t-b j))=
 t*t*policy_sum n (fun j=>a j*a j)-2*t*policy_sum n (fun j=>a j*b j)+policy_sum n (fun j=>b j*b j).
Proof. induction n as [|n IH];intros a b t;cbn;[ring|rewrite IH;ring]. Qed.
Theorem policy_sum_cauchy_schwarz : forall n a b,
 policy_sum n (fun j=>a j*b j)*policy_sum n (fun j=>a j*b j)<=policy_sum n (fun j=>a j*a j)*policy_sum n (fun j=>b j*b j).
Proof.
 intros n a b.
 set (A:=policy_sum n (fun j=>a j*a j));set (B:=policy_sum n (fun j=>b j*b j));set (C:=policy_sum n (fun j=>a j*b j)).
 assert (A0:0<=A) by apply policy_group_squares_nonneg.
 assert (B0:0<=B) by apply policy_group_squares_nonneg.
 destruct (Req_dec A 0) as [Zero|Positive].
 - assert (Each:forall j,(j<n)%nat -> a j=0).
   { intros j J;pose proof (policy_sum_term n (fun j=>a j*a j) j J ltac:(intros;apply policy_group_square_nonneg)) as T.
     fold A in T;rewrite Zero in T;nra. }
   assert (C0:C=0).
   { unfold C;rewrite (policy_sum_ext n _ (fun _=>0)) by (intros j J;rewrite (Each j J);ring).
     rewrite policy_sum_const;ring. }
   rewrite C0,Zero;lra.
 - assert (AP:0<A) by lra.
   pose proof (policy_sum_nonneg n (fun j=>(a j*(C/A)-b j)*(a j*(C/A)-b j)) ltac:(intros;apply policy_group_square_nonneg)) as Q.
   rewrite policy_group_quadratic in Q;fold A B C in Q.
   replace (C/A*(C/A)*A-2*(C/A)*C+B) with ((A*B-C*C)/A) in Q by (field;lra).
   assert (0<=A*B-C*C);[|lra].
   replace (A*B-C*C) with ((A*B-C*C)/A*A) by (field;lra);apply Rmult_le_pos;lra.
Qed.

(** ** The mean and the scale under perturbation *)
Theorem policy_mean_perturbation : forall n f f' e,(0<n)%nat -> (forall j,(j<n)%nat -> Rabs (f' j-f j)<=e j) ->
 Rabs (policy_mean n f'-policy_mean n f)<=policy_mean n e.
Proof.
 intros n f f' e N Bound;rewrite policy_mean_minus;unfold policy_mean.
 pose proof (policy_group_count n N) as NP.
 unfold Rdiv;rewrite Rabs_mult,(Rabs_pos_eq (/INR n)) by (left;apply Rinv_0_lt_compat;lra).
 apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;lra|apply policy_group_sum_envelope;exact Bound].
Qed.

Lemma policy_group_square_expand : forall n a d,policy_sum n (fun j=>(a j+d j)*(a j+d j))=
 policy_sum n (fun j=>a j*a j)+2*policy_sum n (fun j=>a j*d j)+policy_sum n (fun j=>d j*d j).
Proof. induction n as [|n IH];intros a d;cbn;[ring|rewrite IH;ring]. Qed.
Lemma policy_group_centered : forall n d c,policy_sum n (fun j=>(d j-c)*(d j-c))=
 policy_sum n (fun j=>d j*d j)-2*c*policy_sum n d+INR n*c*c.
Proof. induction n as [|n IH];intros d c;cbn -[INR];[cbn;ring|rewrite IH,S_INR;ring]. Qed.
Lemma policy_group_centered_le : forall n d,(0<n)%nat ->
 policy_sum n (fun j=>(d j-policy_sum n d/INR n)*(d j-policy_sum n d/INR n))<=policy_sum n (fun j=>d j*d j).
Proof.
 intros n d N;rewrite policy_group_centered;pose proof (policy_group_count n N).
 set (s:=policy_sum n d);replace (-2*(s/INR n)*s+INR n*(s/INR n)*(s/INR n)) with (-(s*s/INR n)) by (field;lra).
 assert (0<=s*s/INR n) by (apply Rmult_le_pos;[nra|left;apply Rinv_0_lt_compat;lra]).
 replace (policy_sum n (fun j=>d j*d j)-2*(s/INR n)*s+INR n*(s/INR n)*(s/INR n)) with
  (policy_sum n (fun j=>d j*d j)+(-2*(s/INR n)*s+INR n*(s/INR n)*(s/INR n))) by ring.
 replace (-2*(s/INR n)*s+INR n*(s/INR n)*(s/INR n)) with (-(s*s/INR n)) by (field;lra);lra.
Qed.
Lemma policy_sqrt_le_square : forall x y,0<=y -> x<=y*y -> sqrt x<=y.
Proof. intros x y Y X;rewrite <-(sqrt_square y Y);apply sqrt_le_1_alt;exact X. Qed.

(** One side of the scale perturbation: [scale f' <= scale f + sqrt (sum (f' - f)^2 / n)]. *)
Lemma policy_scale_upper : forall n eps f f',(0<n)%nat -> 0<=eps ->
 policy_scale eps n f'<=policy_scale eps n f+sqrt (policy_sum n (fun j=>(f' j-f j)*(f' j-f j))/INR n).
Proof.
 intros n eps f f' N E;pose proof (policy_group_count n N) as NP.
 set (mu:=policy_mean n f);set (mu':=policy_mean n f').
 set (a:=fun j=>f j-mu);set (dl:=fun j=>(f' j-f j)-(mu'-mu)).
 set (A:=policy_sum n (fun j=>a j*a j));set (B:=policy_sum n (fun j=>dl j*dl j));set (C:=policy_sum n (fun j=>a j*dl j)).
 set (Dd:=policy_sum n (fun j=>(f' j-f j)*(f' j-f j))).
 assert (A0:0<=A) by apply policy_group_squares_nonneg.
 assert (B0:0<=B) by apply policy_group_squares_nonneg.
 assert (CS:C*C<=A*B) by apply policy_sum_cauchy_schwarz.
 assert (BD:B<=Dd).
 { unfold B,dl;assert (Diff:mu'-mu=policy_sum n (fun j=>f' j-f j)/INR n) by (unfold mu,mu';rewrite policy_mean_minus;reflexivity).
   rewrite Diff;apply (policy_group_centered_le n (fun j=>f' j-f j) N). }
 assert (Var:policy_variance n f=A/INR n) by reflexivity.
 assert (Var':policy_variance n f'=(A+2*C+B)/INR n).
 { unfold policy_variance;fold mu'.
   rewrite (policy_sum_ext n (fun j=>(f' j-mu')*(f' j-mu')) (fun j=>(a j+dl j)*(a j+dl j)))
    by (intros j J;unfold a,dl;ring).
   rewrite policy_group_square_expand;reflexivity. }
 unfold policy_scale;rewrite Var,Var'.
 set (y:=sqrt (A/INR n+eps)+sqrt (B/INR n)).
 assert (AN:0<=A/INR n) by (apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
 assert (BN:0<=B/INR n) by (apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
 assert (Cross:C/INR n<=sqrt (A/INR n+eps)*sqrt (B/INR n)).
 { assert (Sq:C/INR n*(C/INR n)<=A/INR n*(B/INR n)).
   { replace (C/INR n*(C/INR n)) with (C*C/(INR n*INR n)) by (field;lra).
     replace (A/INR n*(B/INR n)) with (A*B/(INR n*INR n)) by (field;lra).
     unfold Rdiv;apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;nra|exact CS]. }
   pose proof (Rle_abs (C/INR n)) as Abs.
   rewrite <-sqrt_Rsqr_abs in Abs;unfold Rsqr in Abs.
   pose proof (sqrt_le_1_alt _ _ Sq) as Root;rewrite (sqrt_mult_alt (A/INR n) (B/INR n) AN) in Root.
   pose proof (sqrt_le_1_alt (A/INR n) (A/INR n+eps) ltac:(lra)) as Larger.
   pose proof (sqrt_pos (B/INR n)).
   assert (sqrt (A/INR n)*sqrt (B/INR n)<=sqrt (A/INR n+eps)*sqrt (B/INR n)) by (apply Rmult_le_compat_r;lra).
   lra. }
 assert (Y:sqrt ((A+2*C+B)/INR n+eps)<=y).
 { apply policy_sqrt_le_square;[unfold y;pose proof (sqrt_pos (A/INR n+eps));pose proof (sqrt_pos (B/INR n));lra|].
   unfold y;replace ((sqrt (A/INR n+eps)+sqrt (B/INR n))*(sqrt (A/INR n+eps)+sqrt (B/INR n))) with
    (sqrt (A/INR n+eps)*sqrt (A/INR n+eps)+2*(sqrt (A/INR n+eps)*sqrt (B/INR n))+sqrt (B/INR n)*sqrt (B/INR n)) by ring.
   rewrite sqrt_sqrt by lra;rewrite sqrt_sqrt by lra.
   replace ((A+2*C+B)/INR n+eps) with (A/INR n+eps+2*(C/INR n)+B/INR n) by (field;lra);lra. }
 assert (sqrt (B/INR n)<=sqrt (Dd/INR n)).
 { apply sqrt_le_1_alt;unfold Rdiv;apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;lra|exact BD]. }
 unfold y in Y;lra.
Qed.

Theorem policy_scale_perturbation : forall n eps f f' e,(0<n)%nat -> 0<=eps ->
 (forall j,(j<n)%nat -> Rabs (f' j-f j)<=e j) ->
 Rabs (policy_scale eps n f'-policy_scale eps n f)<=policy_rms n e.
Proof.
 intros n eps f f' e N E Bound.
 pose proof (policy_scale_upper n eps f f' N E) as Up.
 pose proof (policy_scale_upper n eps f' f N E) as Down.
 rewrite (policy_sum_ext n (fun j=>(f j-f' j)*(f j-f' j)) (fun j=>(f' j-f j)*(f' j-f j))) in Down by (intros;ring).
 pose proof (policy_rms_le n (fun j=>f' j-f j) e Bound) as R.
 apply Rabs_le;lra.
Qed.

(** ** The normalized value under perturbation *)
Theorem policy_normalize_core : forall x x' m m' S S',0<S -> 0<S' ->
 Rabs ((x'-m')/S'-(x-m)/S)<=(Rabs (x'-x)+Rabs (m'-m)+Rabs ((x'-m')/S')*Rabs (S'-S))/S.
Proof.
 intros x x' m m' S S' SP SP'.
 replace ((x'-m')/S'-(x-m)/S) with (((x'-x)-(m'-m)+(x'-m')/S'*(S-S'))/S) by (field;lra).
 unfold Rdiv at 1;rewrite Rabs_mult,(Rabs_pos_eq (/S)) by (left;apply Rinv_0_lt_compat;lra).
 unfold Rdiv;apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;lra|].
 set (p:=x'-x);set (q:=m'-m);set (z:=(x'-m')*/S').
 replace (p-q+z*(S-S')) with ((p+-q)+z*(-(S'-S))) by ring.
 pose proof (Rabs_triang (p+-q) (z*(-(S'-S)))) as T1.
 pose proof (Rabs_triang p (-q)) as T2.
 rewrite Rabs_mult,Rabs_Ropp in T1;rewrite Rabs_Ropp in T2.
 lra.
Qed.

(** With the scale [S] of the exact group. *)
Theorem policy_normalize_perturbation_exact : forall eps na nb (a a' ea b b' eb:nat->R) x x' e,
 0<eps -> (0<na)%nat -> (0<nb)%nat -> Rabs (x'-x)<=e ->
 (forall j,(j<na)%nat -> Rabs (a' j-a j)<=ea j) -> (forall j,(j<nb)%nat -> Rabs (b' j-b j)<=eb j) ->
 Rabs (policy_norm_value eps na a' nb b' x'-policy_norm_value eps na a nb b x)<=
  (e+policy_mean na ea+Rabs (policy_norm_value eps na a' nb b' x')*policy_rms nb eb)/policy_scale eps nb b.
Proof.
 intros eps na nb a a' ea b b' eb x x' e E NA NB X A B.
 pose proof (policy_scale_positive eps nb b NB E) as S.
 pose proof (policy_scale_positive eps nb b' NB E) as S'.
 pose proof (policy_normalize_core x x' (policy_mean na a) (policy_mean na a') _ _ S S') as Core.
 pose proof (policy_mean_perturbation na a a' ea NA A) as M.
 pose proof (policy_scale_perturbation nb eps b b' eb NB ltac:(lra) B) as R.
 unfold policy_norm_value;eapply Rle_trans;[exact Core|].
 unfold Rdiv;apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;lra|].
 pose proof (Rabs_pos ((x'-policy_mean na a')*/policy_scale eps nb b')).
 assert (Rabs ((x'-policy_mean na a')*/policy_scale eps nb b')*Rabs (policy_scale eps nb b'-policy_scale eps nb b)<=
   Rabs ((x'-policy_mean na a')*/policy_scale eps nb b')*policy_rms nb eb) by (apply Rmult_le_compat_l;lra).
 lra.
Qed.

(** With the statistics of the computed input only: [S >= Rmax (S' - rms eb) (sqrt eps)]. *)
Lemma policy_norm_gain_lower : forall eps nb (b b' eb:nat->R),0<eps -> (0<nb)%nat ->
 (forall j,(j<nb)%nat -> Rabs (b' j-b j)<=eb j) ->
 0<Rmax (policy_scale eps nb b'-policy_rms nb eb) (sqrt eps) /\
 Rmax (policy_scale eps nb b'-policy_rms nb eb) (sqrt eps)<=policy_scale eps nb b.
Proof.
 intros eps nb b b' eb E NB B.
 pose proof (sqrt_lt_R0 eps E);pose proof (Rmax_r (policy_scale eps nb b'-policy_rms nb eb) (sqrt eps)).
 split;[lra|apply Rmax_lub].
 - pose proof (policy_scale_perturbation nb eps b b' eb NB ltac:(lra) B) as R;apply policy_abs_bounds in R;lra.
 - apply policy_scale_lower;[exact NB|lra].
Qed.
Lemma policy_div_le_lower : forall num R S,0<=num -> 0<R -> R<=S -> num/S<=num/R.
Proof.
 intros num R S N RP RS;unfold Rdiv;apply Rmult_le_compat_l;[exact N|apply Rinv_le_contravar;lra].
Qed.

Theorem policy_normalize_perturbation : forall eps na nb (a a' ea b b' eb:nat->R) x x' e,
 0<eps -> (0<na)%nat -> (0<nb)%nat -> Rabs (x'-x)<=e ->
 (forall j,(j<na)%nat -> Rabs (a' j-a j)<=ea j) -> (forall j,(j<nb)%nat -> Rabs (b' j-b j)<=eb j) ->
 Rabs (policy_norm_value eps na a' nb b' x'-policy_norm_value eps na a nb b x)<=
  (e+policy_mean na ea+Rabs (policy_norm_value eps na a' nb b' x')*policy_rms nb eb)/
  Rmax (policy_scale eps nb b'-policy_rms nb eb) (sqrt eps).
Proof.
 intros eps na nb a a' ea b b' eb x x' e E NA NB X A B.
 pose proof (policy_normalize_perturbation_exact eps na nb a a' ea b b' eb x x' e E NA NB X A B) as Exact.
 destruct (policy_norm_gain_lower eps nb b b' eb E NB B) as [Positive Lower].
 eapply Rle_trans;[exact Exact|apply policy_div_le_lower;[|exact Positive|exact Lower]].
 assert (0<=policy_mean na ea).
 { pose proof (policy_mean_perturbation na a a' ea NA A);pose proof (Rabs_pos (policy_mean na a'-policy_mean na a));lra. }
 pose proof (Rabs_pos (x'-x));pose proof (policy_rms_nonneg nb eb).
 pose proof (Rabs_pos (policy_norm_value eps na a' nb b' x'));nra.
Qed.

(** A member of a group is normalized to at most [sqrt n], and the uniform bound follows. *)
Lemma policy_normalized_member : forall eps n b j,0<eps -> (0<n)%nat -> (j<n)%nat ->
 Rabs (policy_norm_value eps n b n b (b j))<=sqrt (INR n).
Proof.
 intros eps n b j E N J;unfold policy_norm_value.
 pose proof (policy_group_count n N) as NP.
 pose proof (policy_variance_nonneg n b N) as V0.
 set (mu:=policy_mean n b) in *;set (V:=policy_variance n b) in *.
 pose proof (policy_scale_square eps n b N ltac:(lra)) as Sq;fold V in Sq.
 pose proof (policy_scale_positive eps n b N E) as SP.
 set (S:=policy_scale eps n b) in *.
 assert (Term:(b j-mu)*(b j-mu)<=INR n*V).
 { pose proof (policy_sum_term n (fun k=>(b k-mu)*(b k-mu)) j J ltac:(intros;apply policy_group_square_nonneg)) as T.
   cbv beta in T;replace (INR n*V) with (policy_sum n (fun k=>(b k-mu)*(b k-mu))) by (unfold V,policy_variance;fold mu;field;lra).
   exact T. }
 assert (Z:(b j-mu)/S*((b j-mu)/S)<=INR n).
 { replace ((b j-mu)/S*((b j-mu)/S)) with ((b j-mu)*(b j-mu)/(S*S)) by (field;lra).
   rewrite Sq;apply (Rmult_le_reg_r (V+eps));[lra|].
   unfold Rdiv;rewrite Rmult_assoc,Rinv_l by lra;nra. }
 rewrite <-sqrt_Rsqr_abs;apply sqrt_le_1_alt;unfold Rsqr;exact Z.
Qed.
Theorem policy_normalize_uniform : forall eps n (b b' eb:nat->R) emax i,0<eps -> (0<n)%nat -> (i<n)%nat ->
 (forall j,(j<n)%nat -> Rabs (b' j-b j)<=eb j) -> (forall j,(j<n)%nat -> eb j<=emax) ->
 Rabs (policy_norm_value eps n b' n b' (b' i)-policy_norm_value eps n b n b (b i))<=(2+sqrt (INR n))*emax/sqrt eps.
Proof.
 intros eps n b b' eb emax i E N I B Max.
 pose proof (policy_normalize_perturbation eps n n b b' eb b b' eb (b i) (b' i) (eb i) E N N (B i I) B B) as P.
 destruct (policy_norm_gain_lower eps n b b' eb E N B) as [Positive _].
 pose proof (Rmax_r (policy_scale eps n b'-policy_rms n eb) (sqrt eps)) as RootLe.
 pose proof (sqrt_lt_R0 eps E) as Root.
 assert (Env:forall j,(j<n)%nat -> 0<=eb j<=emax).
 { intros j J;pose proof (B j J);pose proof (Rabs_pos (b' j-b j));pose proof (Max j J);lra. }
 assert (M:policy_mean n eb<=emax) by (apply policy_mean_bounded;[exact N|intros j J;apply Env,J]).
 assert (R:policy_rms n eb<=emax) by (apply policy_rms_bounded;[exact N|exact Env]).
 pose proof (policy_normalized_member eps n b' i E N I) as Z.
 pose proof (Env i I) as [EI0 EI].
 assert (Num:eb i+policy_mean n eb+Rabs (policy_norm_value eps n b' n b' (b' i))*policy_rms n eb<=(2+sqrt (INR n))*emax).
 { pose proof (policy_rms_nonneg n eb);pose proof (Rabs_pos (policy_norm_value eps n b' n b' (b' i))).
   pose proof (sqrt_pos (INR n)).
   assert (Rabs (policy_norm_value eps n b' n b' (b' i))*policy_rms n eb<=sqrt (INR n)*emax) by (apply Rmult_le_compat;lra).
   lra. }
 eapply Rle_trans;[exact P|].
 assert (NumPos:0<=eb i+policy_mean n eb+Rabs (policy_norm_value eps n b' n b' (b' i))*policy_rms n eb).
 { pose proof (policy_rms_nonneg n eb);pose proof (Rabs_pos (policy_norm_value eps n b' n b' (b' i)));
   assert (0<=policy_mean n eb) by (unfold policy_mean;apply Rmult_le_pos;
     [apply policy_sum_nonneg;intros j J;apply Env,J|left;apply Rinv_0_lt_compat,policy_group_count,N]);nra. }
 eapply Rle_trans;[apply (policy_div_le_lower _ (sqrt eps));[exact NumPos|exact Root|exact RootLe]|].
 unfold Rdiv;apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat,Root|exact Num].
Qed.

(** ** Groupings and the normalization stage *)
Record policy_grouping := {
 policy_group_size:nat;
 policy_group_member:nat->nat->nat;
 policy_group_of:nat->nat
}.
(** The members of the group of index [i], read from [v]. *)
Definition policy_group_values (g:policy_grouping) (v:nat->R) (i:nat) : nat->R :=
 fun j=>v (policy_group_member g (policy_group_of g i) j).
Definition policy_norm_exact (eps:R) (ga gb:policy_grouping) (gamma beta v:nat->R) : nat->R :=
 fun i=>gamma i*policy_norm_value eps (policy_group_size ga) (policy_group_values ga v i)
   (policy_group_size gb) (policy_group_values gb v i) (v i)+beta i.
Definition policy_norm_carry (eps:R) (ga gb:policy_grouping) (gamma x E:nat->R) : nat->R :=
 fun i=>Rabs (gamma i)*
  ((E i+policy_mean (policy_group_size ga) (policy_group_values ga E i)+
    Rabs (policy_norm_value eps (policy_group_size ga) (policy_group_values ga x i)
      (policy_group_size gb) (policy_group_values gb x i) (x i))*
    policy_rms (policy_group_size gb) (policy_group_values gb E i))/
   Rmax (policy_scale eps (policy_group_size gb) (policy_group_values gb x i)-
     policy_rms (policy_group_size gb) (policy_group_values gb E i)) (sqrt eps)).
(** The normalization stage read from the computed input [x]: its carry uses [x]'s statistics. *)
Definition policy_norm_stage (eps:R) (ga gb:policy_grouping) (gamma beta x:nat->R) : policy_stage :=
 {|policy_stage_exact:=policy_norm_exact eps ga gb gamma beta;policy_stage_carry:=policy_norm_carry eps ga gb gamma x|}.

Theorem policy_norm_stage_carries : forall eps ga gb gamma beta x,0<eps ->
 (0<policy_group_size ga)%nat -> (0<policy_group_size gb)%nat ->
 policy_stage_carries (policy_norm_stage eps ga gb gamma beta x) x (policy_norm_exact eps ga gb gamma beta x).
Proof.
 intros eps ga gb gamma beta x E NA NB xstar En Envelope i;cbn.
 pose proof (policy_normalize_perturbation eps _ _
   (policy_group_values ga xstar i) (policy_group_values ga x i) (policy_group_values ga En i)
   (policy_group_values gb xstar i) (policy_group_values gb x i) (policy_group_values gb En i)
   (xstar i) (x i) (En i) E NA NB (Envelope i) (fun j _=>Envelope _) (fun j _=>Envelope _)) as P.
 unfold policy_norm_exact,policy_norm_carry.
 replace (gamma i*policy_norm_value eps (policy_group_size ga) (policy_group_values ga x i) (policy_group_size gb)
   (policy_group_values gb x i) (x i)+beta i-
   (gamma i*policy_norm_value eps (policy_group_size ga) (policy_group_values ga xstar i) (policy_group_size gb)
   (policy_group_values gb xstar i) (xstar i)+beta i)) with
  (gamma i*(policy_norm_value eps (policy_group_size ga) (policy_group_values ga x i) (policy_group_size gb)
   (policy_group_values gb x i) (x i)-policy_norm_value eps (policy_group_size ga) (policy_group_values ga xstar i)
   (policy_group_size gb) (policy_group_values gb xstar i) (xstar i))) by ring.
 rewrite Rabs_mult;apply Rmult_le_compat_l;[apply Rabs_pos|exact P].
Qed.

(** A normalization stage whose result [y] is within [B] of the exact normalization of the input it read. *)
Theorem policy_norm_budget_stage : forall eps ga gb gamma beta (x y B:nat->R),0<eps ->
 (0<policy_group_size ga)%nat -> (0<policy_group_size gb)%nat ->
 policy_envelope y (policy_norm_exact eps ga gb gamma beta x) B ->
 policy_stage_carries {|policy_stage_exact:=policy_norm_exact eps ga gb gamma beta;
   policy_stage_carry:=fun E i=>policy_norm_carry eps ga gb gamma x E i+B i|} x y.
Proof.
 intros eps ga gb gamma beta x y B E NA NB Budget.
 apply (policy_budget_stage (policy_norm_exact eps ga gb gamma beta) (policy_norm_exact eps ga gb gamma beta)
   (policy_norm_carry eps ga gb gamma x) B x y);[|exact Budget].
 intros xstar Env Envelope;apply (policy_norm_stage_carries eps ga gb gamma beta x E NA NB xstar Env Envelope).
Qed.

(** ** Batch norm in eval mode: running statistics *)
Definition policy_batch_norm_eval_exact (eps:R) (ch:nat->nat) (rm rv gamma beta v:nat->R) : nat->R :=
 fun i=>gamma (ch i)*((v i-rm (ch i))/sqrt (rv (ch i)+eps))+beta (ch i).
Definition policy_batch_norm_eval_stage (eps:R) (ch:nat->nat) (rm rv gamma beta:nat->R) : policy_stage :=
 {|policy_stage_exact:=policy_batch_norm_eval_exact eps ch rm rv gamma beta;
   policy_stage_carry:=fun E i=>Rabs (gamma (ch i))/sqrt (rv (ch i)+eps)*E i|}.
Theorem policy_batch_norm_eval_carries : forall eps ch rm rv gamma beta x,(forall c,0<rv c+eps) ->
 policy_stage_carries (policy_batch_norm_eval_stage eps ch rm rv gamma beta) x (policy_batch_norm_eval_exact eps ch rm rv gamma beta x).
Proof.
 intros eps ch rm rv gamma beta x Positive xstar E Env i;cbn;unfold policy_batch_norm_eval_exact.
 pose proof (sqrt_lt_R0 _ (Positive (ch i))) as R.
 replace (gamma (ch i)*((x i-rm (ch i))/sqrt (rv (ch i)+eps))+beta (ch i)-
   (gamma (ch i)*((xstar i-rm (ch i))/sqrt (rv (ch i)+eps))+beta (ch i))) with
  (gamma (ch i)/sqrt (rv (ch i)+eps)*(x i-xstar i)) by (field;lra).
 rewrite Rabs_mult;unfold Rdiv at 1 2;rewrite Rabs_mult,(Rabs_pos_eq (/sqrt (rv (ch i)+eps))) by (left;apply Rinv_0_lt_compat,R).
 apply Rmult_le_compat_l;[apply Rmult_le_pos;[apply Rabs_pos|left;apply Rinv_0_lt_compat,R]|apply Env].
Qed.

(** ** Centering: subtraction of a group mean *)
Definition policy_center_exact (g:policy_grouping) (v:nat->R) : nat->R :=
 fun i=>v i-policy_mean (policy_group_size g) (policy_group_values g v i).
Definition policy_center_stage (g:policy_grouping) : policy_stage :=
 {|policy_stage_exact:=policy_center_exact g;
   policy_stage_carry:=fun E i=>E i+policy_mean (policy_group_size g) (policy_group_values g E i)|}.
Theorem policy_center_carries : forall g x,(0<policy_group_size g)%nat ->
 policy_stage_carries (policy_center_stage g) x (policy_center_exact g x).
Proof.
 intros g x N xstar E Env i;cbn;unfold policy_center_exact.
 pose proof (policy_mean_perturbation _ (policy_group_values g xstar i) (policy_group_values g x i)
   (policy_group_values g E i) N (fun j _=>Env _)) as M.
 replace (x i-policy_mean (policy_group_size g) (policy_group_values g x i)-
   (xstar i-policy_mean (policy_group_size g) (policy_group_values g xstar i))) with
  ((x i-xstar i)+-(policy_mean (policy_group_size g) (policy_group_values g x i)-
     policy_mean (policy_group_size g) (policy_group_values g xstar i))) by ring.
 pose proof (Rabs_triang (x i-xstar i) (-(policy_mean (policy_group_size g) (policy_group_values g x i)-
   policy_mean (policy_group_size g) (policy_group_values g xstar i))));rewrite Rabs_Ropp in *.
 pose proof (Env i);lra.
Qed.

(** ** Exact identities *)
(** A per-group constant (a convolution bias) cancels: [norm (v + c) = norm v]. *)
Lemma policy_mean_shift : forall n f c,(0<n)%nat -> policy_mean n (fun j=>f j+c)=policy_mean n f+c.
Proof. intros n f c N;rewrite (policy_mean_ext n _ (fun j=>1*f j+c)) by (intros;ring);rewrite policy_mean_affine by exact N;ring. Qed.
Lemma policy_variance_shift : forall n f c,(0<n)%nat -> policy_variance n (fun j=>f j+c)=policy_variance n f.
Proof.
 intros n f c N;unfold policy_variance;rewrite policy_mean_shift by exact N.
 rewrite (policy_sum_ext n _ (fun j=>(f j-policy_mean n f)*(f j-policy_mean n f))) by (intros;ring);reflexivity.
Qed.
Lemma policy_mean_shift_ext : forall n f f' c,(0<n)%nat -> (forall j,(j<n)%nat -> f' j=f j+c) ->
 policy_mean n f'=policy_mean n f+c.
Proof. intros n f f' c N Same;rewrite (policy_mean_ext n f' (fun j=>f j+c) Same);apply policy_mean_shift,N. Qed.
Lemma policy_variance_shift_ext : forall n f f' c,(0<n)%nat -> (forall j,(j<n)%nat -> f' j=f j+c) ->
 policy_variance n f'=policy_variance n f.
Proof.
 intros n f f' c N Same;unfold policy_variance;rewrite (policy_mean_shift_ext n f f' c N Same).
 rewrite (policy_sum_ext n (fun j=>(f' j-(policy_mean n f+c))*(f' j-(policy_mean n f+c)))
   (fun j=>(f j-policy_mean n f)*(f j-policy_mean n f))) by (intros j J;rewrite (Same j J);ring);reflexivity.
Qed.
Theorem policy_norm_shift : forall eps ga gb gamma beta (v c:nat->R) i,
 (0<policy_group_size ga)%nat -> (0<policy_group_size gb)%nat ->
 (forall j,(j<policy_group_size ga)%nat -> c (policy_group_member ga (policy_group_of ga i) j)=c i) ->
 (forall j,(j<policy_group_size gb)%nat -> c (policy_group_member gb (policy_group_of gb i) j)=c i) ->
 policy_norm_exact eps ga gb gamma beta (fun k=>v k+c k) i=policy_norm_exact eps ga gb gamma beta v i.
Proof.
 intros eps ga gb gamma beta v c i NA NB CA CB;unfold policy_norm_exact,policy_norm_value,policy_scale.
 rewrite (policy_mean_shift_ext _ (policy_group_values ga v i) (policy_group_values ga (fun k=>v k+c k) i) (c i) NA)
  by (intros j J;unfold policy_group_values;rewrite (CA j J);reflexivity).
 rewrite (policy_variance_shift_ext _ (policy_group_values gb v i) (policy_group_values gb (fun k=>v k+c k) i) (c i) NB)
  by (intros j J;unfold policy_group_values;rewrite (CB j J);reflexivity).
 unfold Rdiv;ring.
Qed.

(** A normalization followed by the subtraction of a slice mean, where the slice [gs] of [i] lies in the
    normalized group of [i] and [gamma], [beta] are constant on it, is the slice-centred normalization
    [gamma i (v i - mean_s v)/S_c]: [beta] cancels. *)
Theorem policy_center_after_norm : forall eps (gs gc:policy_grouping) gamma beta v i,
 (0<policy_group_size gs)%nat ->
 (forall j,(j<policy_group_size gs)%nat ->
   policy_group_of gc (policy_group_member gs (policy_group_of gs i) j)=policy_group_of gc i /\
   gamma (policy_group_member gs (policy_group_of gs i) j)=gamma i /\
   beta (policy_group_member gs (policy_group_of gs i) j)=beta i) ->
 policy_center_exact gs (policy_norm_exact eps gc gc gamma beta v) i=policy_norm_exact eps gs gc gamma (fun _=>0) v i.
Proof.
 intros eps gs gc gamma beta v i N Slice;unfold policy_center_exact,policy_norm_exact,policy_norm_value.
 set (mc:=policy_mean (policy_group_size gc) (policy_group_values gc v i)).
 set (S:=policy_scale eps (policy_group_size gc) (policy_group_values gc v i)).
 assert (Members:policy_mean (policy_group_size gs) (policy_group_values gs (fun k=>gamma k*
     ((v k-policy_mean (policy_group_size gc) (policy_group_values gc v k))/
      policy_scale eps (policy_group_size gc) (policy_group_values gc v k))+beta k) i)=
   policy_mean (policy_group_size gs) (fun j=>gamma i/S*policy_group_values gs v i j+(beta i-gamma i*mc/S))).
 { apply policy_mean_ext;intros j J;unfold policy_group_values;destruct (Slice j J) as [G [Ga Be]].
   rewrite Ga,Be;unfold policy_group_values in mc,S;rewrite G;fold mc S;unfold Rdiv;ring. }
 change (policy_group_values gc v i) with (policy_group_values gc v i) in *.
 fold mc S;rewrite Members,policy_mean_affine by exact N.
 unfold Rdiv;ring.
Qed.

(** ** Groupings of a row-major [N, C, P] tensor *)
(** Contiguous groups of [n]: instance norm ([n = P]), group norm ([n = Cg * P]) and layer norm. *)
Definition policy_contiguous (n:nat) : policy_grouping :=
 {|policy_group_size:=n;policy_group_member:=fun g j=>(g*n+j)%nat;policy_group_of:=fun i=>(i/n)%nat|}.
Definition policy_instance_norm_grouping (P:nat) := policy_contiguous P.
Definition policy_group_norm_grouping (Cg P:nat) := policy_contiguous (Cg*P).
Definition policy_layer_norm_grouping (M:nat) := policy_contiguous M.
(** Batch norm in training mode: channel [c = (i / P) mod C] over its [N * P] words. *)
Definition policy_batch_norm_grouping (N C P:nat) : policy_grouping :=
 {|policy_group_size:=(N*P)%nat;
   policy_group_member:=fun c j=>(((j/P)*C+c)*P+j mod P)%nat;
   policy_group_of:=fun i=>((i/P) mod C)%nat|}.

Lemma policy_contiguous_member : forall n i,(0<n)%nat ->
 policy_group_member (policy_contiguous n) (policy_group_of (policy_contiguous n) i) (i mod n)=i /\
 (i mod n<policy_group_size (policy_contiguous n))%nat.
Proof.
 intros n i N;cbn;split;[|apply Nat.mod_upper_bound;lia].
 pose proof (Nat.div_mod_eq i n);lia.
Qed.
Lemma policy_batch_norm_member : forall N C P i,(0<C)%nat -> (0<P)%nat -> (i<N*C*P)%nat ->
 policy_group_member (policy_batch_norm_grouping N C P) (policy_group_of (policy_batch_norm_grouping N C P) i)
   ((i/(P*C))*P+i mod P)=i /\
 ((i/(P*C))*P+i mod P<policy_group_size (policy_batch_norm_grouping N C P))%nat.
Proof.
 intros N C P i CP PP I;cbn.
 set (q:=(i/P)%nat);set (r:=(i mod P)%nat).
 assert (Ei:i=(q*P+r)%nat) by (unfold q,r;pose proof (Nat.div_mod_eq i P);lia).
 assert (Rr:(r<P)%nat) by (unfold r;apply Nat.mod_upper_bound;lia).
 assert (Eq:(i/(P*C))%nat=(q/C)%nat) by (unfold q;rewrite Nat.Div0.div_div;reflexivity).
 assert (Eqq:q=(q/C*C+q mod C)%nat) by (pose proof (Nat.div_mod_eq q C);lia).
 assert (Jd:((q/C*P+r)/P)%nat=(q/C)%nat).
 { rewrite Nat.div_add_l by lia;rewrite (Nat.div_small r P Rr);lia. }
 assert (Jm:((q/C*P+r) mod P)%nat=r).
 { rewrite Nat.add_comm,Nat.Div0.mod_add;apply Nat.mod_small,Rr. }
 rewrite Eq,Jd,Jm;split;[|].
 - rewrite <-Eqq;lia.
 - assert (Q:(q<N*C)%nat) by (unfold q;apply Nat.Div0.div_lt_upper_bound;nia).
   assert (QC:(q/C<N)%nat) by (apply Nat.Div0.div_lt_upper_bound;nia).
   nia.
Qed.
(** The channel [(k / P) mod C] of the members of a group. *)
Lemma policy_batch_norm_channel : forall N C P c j,(0<P)%nat -> (c<C)%nat ->
 ((policy_group_member (policy_batch_norm_grouping N C P) c j/P) mod C)%nat=c.
Proof.
 intros N C P c j PP CC;cbn.
 rewrite Nat.div_add_l by lia;rewrite (Nat.div_small (j mod P) P) by (apply Nat.mod_upper_bound;lia).
 rewrite Nat.add_0_r,Nat.add_comm,Nat.Div0.mod_add;apply Nat.mod_small,CC.
Qed.
Lemma policy_contiguous_channel : forall P C i j,(0<P)%nat -> (j<P)%nat ->
 ((policy_group_member (policy_contiguous P) (policy_group_of (policy_contiguous P) i) j/P) mod C)%nat=((i/P) mod C)%nat.
Proof.
 intros P C i j PP J;cbn;rewrite Nat.div_add_l by lia;rewrite (Nat.div_small j P J),Nat.add_0_r;reflexivity.
Qed.

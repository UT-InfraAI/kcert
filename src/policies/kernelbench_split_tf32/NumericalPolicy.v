(** * Numerical policy of the split-TF32 GEMMs against the exact product (#441, #445).

    The per-output envelope. Every published word [v] of a finished run of the
    split-TF32 machine, for an output [(r, c)] whose [kact] A and B words are
    below [2^56] (the machine guard), satisfies

      [|v - sum_k x_k y_k| <= stp_alpha kact * sum_k |x_k y_k| + stp_beta kact]

    ([stp_finished_outputs]), where
    - [stp_alpha kact = ((1+2^-23)^(10*3*ceil(kact/8)) - 1) kappa + 2^-22 (3 + 2^-10)],
      with [kappa = (1+2^-11)^2 (1+2^-10)] (the kept-product norm over
      [sum |x y|]) and the last term the split error of [sg_split_error];
    - [stp_beta kact] is an absolute term below [10^-20] for [kact <= 1024].
    A guarded tile publishes the native word: the bound is [sg_guarded_policy]
    with the integer budget [tc_a100_budget] put in closed form
    ([stp_tc_budget_real]). A tile that fails the guard publishes the source
    word, whose sequential budget is below the same closed form
    ([stp_source_le_tc]). The device premise is the existing hypothesis
    [a100_mma_tf32_numerical_conformance]; nothing else is assumed.

    #7 ([K = 64], one chain). [stp_k64_nonnegative]: in a finished run from
    the initial state (the runs [source_api_split_tf32_refinement] speaks of),
    when every one of the output's 64 A words and 64 B words is a finite FP32
    word in [[0, 2^55]] (the pinned [torch.rand] inputs lie in [[0, 1)]), the
    published word meets [|v - exact| <= 2.94e-5 |exact| + 10^-21], hence
    [|v - exact| <= 1e-4 + 1e-4 |exact|], against the exact real product. The
    v1 contract cannot state the sign of the inputs, so, as for #6
    ([kernelbench_large_k_matmul/NumericalPolicy.v]), the non-negative domain
    is a property of the pinned inputs, not of the contract; the agreement with
    the cuBLAS Model is measured.

    #2 and #6 (split-K, [S] slices of [KS = 1024]). Workspace row [q*M + i] of
    the partials stage is slice [q] of output row [i] ([stp_stage_indices]);
    the reduce stage is the exact ordered FP32 fold of the [S] workspace words
    from [+0] (#425). [stp_splitk_bound] composes each slice's envelope with the
    fold ([policy_add_fold_error]):

      [|C - sum_k x_k y_k| <= ((1+2^-24)^S (1+stp_alpha KS) - 1) sum |x y| + S (1+2^-24)^S stp_beta KS].

    The premises are those of #7 for the [K = S*KS] words of the output, plus
    [sum |x y| <= 2^120] (which excludes overflow in the fold, as for #6).
    On non-negative words this is [|C - exact| <= 4.601e-4 |exact| + 10^-16] at
    [S = 8] (#2, [stp_p2_nonnegative]) and [4.902e-4 |exact| + 10^-16] at
    [S = 512] (#6, [stp_p6_nonnegative]): about 4.60 and 4.90 times the [rtol]
    term on the pinned inputs, so neither certifies [allclose(1e-4, 1e-4)]. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra Psatz Arith.PeanoNat Sorting.Permutation.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingUnits FloatingExpInput FloatingApproxRounding
 PolicySums PolicyOperations PolicyBracket PolicyChains.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm SplitTf32Gemm.
From Kcert.Analyses.tf32mma Require Import Tf32MmaTerms Tf32MmaChain Tf32MmaOperands Tf32MmaOutput.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output SplitTf32Runs.
From Kcert.Analyses.numerics Require Import SplitTf32Words SplitTf32Numerics SplitTf32Policy Tf32SourceChain Tf32MmaNumerics.
From Kcert.Policies.kernelbench_large_k_matmul Require Import NumericalPolicy.
Import ListNotations.
Open Scope R_scope.

(** ** The integer budgets in closed form *)
Lemma stp_ceil_real : forall x d,(0<d)%Z -> IZR (budget_ceil x d)<=IZR x/IZR d+1.
Proof.
  intros x d D;unfold budget_ceil.
  pose proof (Z.mul_div_le (x+d-1) d D) as M.
  apply IZR_le in M;rewrite mult_IZR,minus_IZR,plus_IZR in M.
  assert (Dp:0<IZR d) by (apply IZR_lt;exact D).
  set (q:=IZR ((x+d-1)/d)) in *.
  apply Rmult_le_reg_l with (IZR d);[exact Dp|].
  replace (IZR d*(IZR x/IZR d+1)) with (IZR x+IZR d) by (field;lra).
  lra.
Qed.

(** [accumulation_error_budget n d noise norm <= ((1+1/d)^n - 1) (norm + d (noise + 1))]. *)
Lemma stp_budget_real : forall n d noise norm,(0<d)%Z ->
  IZR (accumulation_error_budget n d noise norm)<=((1+/IZR d)^n-1)*(IZR norm+IZR d*(IZR noise+1)).
Proof.
  intros n d noise norm D.
  assert (Dp:0<IZR d) by (apply IZR_lt;exact D).
  assert (Di:0</IZR d) by (apply Rinv_0_lt_compat;exact Dp).
  induction n as [|n IH].
  - cbn [accumulation_error_budget pow];replace (1-1) with 0 by ring;rewrite Rmult_0_l;right;reflexivity.
  - cbn [accumulation_error_budget pow].
    set (p:=accumulation_error_budget n d noise norm) in *.
    pose proof (stp_ceil_real (norm+p) d D) as C;rewrite plus_IZR in C.
    replace ((IZR norm+IZR p)/IZR d) with (IZR norm/IZR d+/IZR d*IZR p) in C by (field;lra).
    rewrite !plus_IZR.
    set (W:=IZR norm+IZR d*(IZR noise+1)) in *.
    set (g:=(1+/IZR d)^n) in *.
    replace ((1+/IZR d)*g-1) with ((g-1)+/IZR d*(g-1)+/IZR d) by ring.
    replace (((g-1)+/IZR d*(g-1)+/IZR d)*W) with ((g-1)*W+/IZR d*((g-1)*W)+(IZR norm/IZR d+(IZR noise+1)))
      by (unfold W;field;lra).
    assert (Q:/IZR d*IZR p<=/IZR d*((g-1)*W)) by (apply Rmult_le_compat_l;lra).
    lra.
Qed.

Definition stp_growth (m:nat) : R := (1+/8388608)^m-1.
Definition stp_flush : R := 8388608*(IZR (2^172)+1)*bpow radix2 (-298).
Definition stp_source_flush : R := 16777216*(IZR (2^148)+1)*bpow radix2 (-298).

Lemma stp_growth_nonneg : forall m,0<=stp_growth m.
Proof. intros m;unfold stp_growth;pose proof (policy_pow_ge_one (/8388608) m ltac:(lra));lra. Qed.
Lemma stp_flush_nonneg : 0<=stp_flush.
Proof.
  unfold stp_flush;apply Rmult_le_pos;[|apply bpow_ge_0].
  pose proof (IZR_le 0 (2^172) ltac:(apply Z.pow_nonneg;lia));lra.
Qed.

Lemma stp_tc_budget_real : forall m T,
  IZR (tc_a100_budget m T)*bpow radix2 (-298)<=stp_growth m*(IZR T*bpow radix2 (-298)+stp_flush).
Proof.
  intros m T;unfold tc_a100_budget.
  pose proof (stp_budget_real m 8388608 (2^172) T ltac:(lia)) as E.
  eapply Rle_trans;[apply Rmult_le_compat_r;[apply bpow_ge_0|exact E]|].
  unfold stp_growth,stp_flush;right;ring.
Qed.

Lemma stp_source_budget_real : forall n T,
  IZR (tf32_source_budget n T)*bpow radix2 (-298)<=((1+/16777216)^n-1)*(IZR T*bpow radix2 (-298)+stp_source_flush).
Proof.
  intros n T;unfold tf32_source_budget.
  pose proof (stp_budget_real n 16777216 (2^148) T ltac:(lia)) as E.
  eapply Rle_trans;[apply Rmult_le_compat_r;[apply bpow_ge_0|exact E]|].
  unfold stp_source_flush;right;ring.
Qed.

(** The sequential source budget of [3*kact] FMAs is below the native envelope. *)
Lemma stp_source_le_tc : forall kact T,(0<=T)%Z ->
  IZR (tf32_source_budget (3*kact) T)*bpow radix2 (-298)<=
  stp_growth (sg_instructions kact*10)*(IZR T*bpow radix2 (-298)+stp_flush).
Proof.
  intros kact T T0.
  eapply Rle_trans;[apply stp_source_budget_real|].
  assert (Tb:0<=IZR T*bpow radix2 (-298)) by (apply Rmult_le_pos;[apply IZR_le;exact T0|apply bpow_ge_0]).
  assert (Flush:stp_source_flush<=stp_flush).
  { unfold stp_source_flush,stp_flush;apply Rmult_le_compat_r;[apply bpow_ge_0|].
    replace (16777216*(IZR (2^148)+1)) with (IZR (16777216*(2^148+1))) by (rewrite mult_IZR,plus_IZR;reflexivity).
    replace (8388608*(IZR (2^172)+1)) with (IZR (8388608*(2^172+1))) by (rewrite mult_IZR,plus_IZR;reflexivity).
    apply IZR_le,Z.leb_le;vm_compute;reflexivity. }
  assert (Sf:0<=stp_source_flush).
  { unfold stp_source_flush;apply Rmult_le_pos;[|apply bpow_ge_0].
    pose proof (IZR_le 0 (2^148) ltac:(apply Z.pow_nonneg;lia));lra. }
  assert (Growth:(1+/16777216)^(3*kact)-1<=stp_growth (sg_instructions kact*10)).
  { unfold stp_growth.
    rewrite pow_mult.
    assert (Three:(1+/16777216)^3<=(1+/8388608)^2) by (cbn [pow];lra).
    assert (A:((1+/16777216)^3)^kact<=((1+/8388608)^2)^kact).
    { apply pow_incr;split;[apply pow_le;lra|exact Three]. }
    replace (((1+/8388608)^2)^kact) with ((1+/8388608)^(2*kact)) in A by (rewrite pow_mult;reflexivity).
    assert (B:(1+/8388608)^(2*kact)<=(1+/8388608)^(sg_instructions kact*10)).
    { apply policy_pow_monotone;[lra|].
      unfold sg_instructions,sg_steps.
      pose proof (Nat.div_mod (kact+7) 8 ltac:(lia));pose proof (Nat.mod_upper_bound (kact+7) 8 ltac:(lia));lia. }
    lra. }
  assert (G0:0<=(1+/16777216)^(3*kact)-1) by (pose proof (policy_pow_ge_one (/16777216) (3*kact) ltac:(lra));lra).
  apply Rmult_le_compat;[exact G0|lra|exact Growth|lra].
Qed.

(** ** Guarded words in real numbers *)
Definition stp_magnitude : R := bpow radix2 56.

Lemma stp_small_real : forall raw,floating_raw_valid Binary32 raw -> tc_smallb raw=true ->
  Rabs (fp32_word_real raw)<=stp_magnitude.
Proof.
  intros raw Valid Small.
  destruct (sw_rna_units raw Valid Small) as [p [j [Ux [_ [_ [_ [_ [_ [Bound _]]]]]]]]].
  destruct (fp32_units_real _ _ Ux) as [_ Rx];rewrite Rx.
  rewrite Rabs_mult,(Rabs_pos_eq (bpow radix2 (-149))) by apply bpow_ge_0.
  rewrite <-abs_IZR.
  apply Z.lt_le_incl,IZR_le in Bound;rewrite (IZR_pow2 205) in Bound by lia.
  unfold stp_magnitude;replace (bpow radix2 56) with (bpow radix2 205*bpow radix2 (-149)) by (rewrite <-bpow_plus;reflexivity).
  apply Rmult_le_compat_r;[apply bpow_ge_0|exact Bound].
Qed.

(** A finite word of magnitude at most [2^55] passes the machine guard. *)
Lemma stp_small_of_real : forall raw,policy_finite raw -> Rabs (fp32_word_real raw)<=bpow radix2 55 ->
  sg_smallb raw=true.
Proof.
  intros raw [Valid Finite] Bound.
  destruct (finite_units_complete Binary32 raw Valid Finite) as [units Units].
  destruct (fp32_units_real _ _ Units) as [_ Rx].
  assert (Small:tc_smallb raw=true).
  { apply (sw_small_of_units raw units Units).
    rewrite Rx,Rabs_mult,(Rabs_pos_eq (bpow radix2 (-149)) (bpow_ge_0 _ _)),<-abs_IZR in Bound.
    replace (bpow radix2 55) with (bpow radix2 204*bpow radix2 (-149)) in Bound by (rewrite <-bpow_plus;reflexivity).
    apply Rmult_le_reg_r in Bound;[|apply bpow_gt_0].
    rewrite <-(IZR_pow2 204) in Bound by lia;apply le_IZR in Bound.
    assert (2^204<2^205)%Z by (apply Z.pow_lt_mono_r;lia);lia. }
  unfold sg_smallb;rewrite Small;cbn [andb].
  exact (proj2 (proj2 (sw_difference_exact raw Valid Small))).
Qed.

(** ** The kept-product norm and the split error, per K position *)
Definition stp_kappa : R := (1+sg_delta)*(1+sg_delta)*(1+2*sg_delta).
Definition stp_split_coefficient : R := sg_delta*sg_delta*(3+2*sg_delta).

Lemma stp_tau_small : 0<sg_tau<=stp_magnitude.
Proof.
  split;[apply bpow_gt_0|unfold sg_tau,stp_magnitude;apply bpow_le;lia].
Qed.

Lemma stp_kept_term : forall x y hx lx hy ly:R,
  Rabs (x-hx)<=sg_residual (Rabs x) -> Rabs (x-hx-lx)<=sg_delta*Rabs (x-hx)+sg_tau ->
  Rabs (y-hy)<=sg_residual (Rabs y) -> Rabs (y-hy-ly)<=sg_delta*Rabs (y-hy)+sg_tau ->
  Rabs x<=stp_magnitude -> Rabs y<=stp_magnitude ->
  Rabs lx*Rabs hy+Rabs hx*Rabs ly+Rabs hx*Rabs hy<=stp_kappa*(Rabs x*Rabs y)+12*sg_tau*stp_magnitude.
Proof.
  intros x y hx lx hy ly Rx Ex Ry Ey Mx My.
  destruct stp_tau_small as [T0 TM].
  unfold sg_residual,sg_delta in *;unfold stp_kappa,sg_delta.
  set (X:=Rabs x) in *;set (Y:=Rabs y) in *;set (M:=stp_magnitude) in *;set (t:=sg_tau) in *.
  assert (X0:0<=X) by apply Rabs_pos;assert (Y0:0<=Y) by apply Rabs_pos.
  assert (Hx:Rabs hx<=(1+/2048)*X+t).
  { replace hx with (x-(x-hx)) by ring;eapply Rle_trans;[apply Rabs_triang|rewrite Rabs_Ropp;fold X;lra]. }
  assert (Hy:Rabs hy<=(1+/2048)*Y+t).
  { replace hy with (y-(y-hy)) by ring;eapply Rle_trans;[apply Rabs_triang|rewrite Rabs_Ropp;fold Y;lra]. }
  assert (Lx:Rabs lx<=/2048*(1+/2048)*X+(2+/2048)*t).
  { replace lx with ((x-hx)-((x-hx)-lx)) by ring.
    eapply Rle_trans;[apply Rabs_triang|rewrite Rabs_Ropp].
    assert (/2048*Rabs (x-hx)<=/2048*(/2048*X+t)) by (apply Rmult_le_compat_l;lra);lra. }
  assert (Ly:Rabs ly<=/2048*(1+/2048)*Y+(2+/2048)*t).
  { replace ly with ((y-hy)-((y-hy)-ly)) by ring.
    eapply Rle_trans;[apply Rabs_triang|rewrite Rabs_Ropp].
    assert (/2048*Rabs (y-hy)<=/2048*(/2048*Y+t)) by (apply Rmult_le_compat_l;lra);lra. }
  assert (P1:Rabs lx*Rabs hy<=(/2048*(1+/2048)*X+(2+/2048)*t)*((1+/2048)*Y+t))
    by (apply Rmult_le_compat;[apply Rabs_pos|apply Rabs_pos|exact Lx|exact Hy]).
  assert (P2:Rabs hx*Rabs ly<=((1+/2048)*X+t)*(/2048*(1+/2048)*Y+(2+/2048)*t))
    by (apply Rmult_le_compat;[apply Rabs_pos|apply Rabs_pos|exact Hx|exact Ly]).
  assert (P3:Rabs hx*Rabs hy<=((1+/2048)*X+t)*((1+/2048)*Y+t))
    by (apply Rmult_le_compat;[apply Rabs_pos|apply Rabs_pos|exact Hx|exact Hy]).
  assert (TX:t*X<=t*M) by (apply Rmult_le_compat_l;lra).
  assert (TY:t*Y<=t*M) by (apply Rmult_le_compat_l;lra).
  assert (TT:t*t<=t*M) by (apply Rmult_le_compat_l;lra).
  nra.
Qed.

Lemma stp_split_term : forall X Y,0<=X<=stp_magnitude -> 0<=Y<=stp_magnitude ->
  sg_split_error X Y<=stp_split_coefficient*(X*Y)+6*sg_tau*stp_magnitude.
Proof.
  intros X Y [X0 Xm] [Y0 Ym].
  destruct stp_tau_small as [T0 TM].
  set (M:=stp_magnitude) in *;set (t:=sg_tau) in *.
  assert (TX:t*X<=t*M) by (apply Rmult_le_compat_l;lra).
  assert (TY:t*Y<=t*M) by (apply Rmult_le_compat_l;lra).
  assert (TT:t*t<=t*M) by (apply Rmult_le_compat_l;lra).
  unfold sg_split_error,sg_residual,stp_split_coefficient,sg_delta;fold t.
  nra.
Qed.

(** ** The envelope of one output *)
Definition stp_allowances kact : nat := (sg_instructions kact*10)%nat.
Definition stp_alpha kact : R := stp_growth (stp_allowances kact)*stp_kappa+stp_split_coefficient.
Definition stp_beta kact : R :=
  stp_growth (stp_allowances kact)*(INR kact*(12*sg_tau*stp_magnitude)+stp_flush)+INR kact*(6*sg_tau*stp_magnitude).
Definition stp_abs s A B kact r c := policy_sum kact (fun k=>Rabs (sg_x s A r k*sg_y s B r c k)).

(** The kept-product norm in real numbers. *)
Lemma stp_norm_real : forall s A B kact r c,sg_policy_premises s A B kact r c ->
  IZR (sg_norm s A B kact r c)*bpow radix2 (-298)=policy_sum kact (fun k=>
    Rabs (fp32_word_real (gt_split_lo (A (gt_a_index s r k))))*Rabs (fp32_word_real (gt_split_hi (B (gt_b_index s r k c))))+
    Rabs (fp32_word_real (gt_split_hi (A (gt_a_index s r k))))*Rabs (fp32_word_real (gt_split_lo (B (gt_b_index s r k c))))+
    Rabs (fp32_word_real (gt_split_hi (A (gt_a_index s r k))))*Rabs (fp32_word_real (gt_split_hi (B (gt_b_index s r k c))))).
Proof.
  intros s A B kact r c Premises.
  unfold sg_norm;rewrite sg_izr_zsum,Rmult_comm,<-policy_sum_scale.
  rewrite (policy_sum_ext _ _ (fun t=>Rabs (fp32_word_real (sg_src_a s A r t))*Rabs (fp32_word_real (sg_src_b s B r c t))))
    by (intros t T;rewrite abs_IZR,Rmult_comm,<-(Rabs_pos_eq (bpow radix2 (-298))) by apply bpow_ge_0;
        rewrite <-Rabs_mult,(sg_term_real s A B kact r c Premises t T),Rabs_mult;reflexivity).
  rewrite sg_policy_sum_triple;apply policy_sum_ext;intros k K.
  unfold sg_src_a,sg_src_b.
  destruct (sg_three_mod k 0 ltac:(lia)) as [M0 D0];destruct (sg_three_mod k 1 ltac:(lia)) as [M1 D1];
    destruct (sg_three_mod k 2 ltac:(lia)) as [M2 D2].
  rewrite Nat.add_0_r in M0,D0;rewrite M0,D0,M1,D1,M2,D2;cbn [sg_part_a sg_part_b Nat.eqb];ring.
Qed.

(** The closed envelope covers the native budget plus the split error. *)
Lemma stp_closed_envelope : forall s A B kact r c,sg_policy_premises s A B kact r c ->
  stp_growth (stp_allowances kact)*(IZR (sg_norm s A B kact r c)*bpow radix2 (-298)+stp_flush)+sg_split_total s A B kact r c<=
  stp_alpha kact*stp_abs s A B kact r c+stp_beta kact.
Proof.
  intros s A B kact r c Premises.
  pose proof Premises as [_ [AValid [BValid [Small _]]]].
  assert (Each:forall k,(k<kact)%nat ->
    let x:=fp32_word_real (A (gt_a_index s r k)) in let y:=fp32_word_real (B (gt_b_index s r k c)) in
    Rabs (fp32_word_real (gt_split_lo (A (gt_a_index s r k))))*Rabs (fp32_word_real (gt_split_hi (B (gt_b_index s r k c))))+
    Rabs (fp32_word_real (gt_split_hi (A (gt_a_index s r k))))*Rabs (fp32_word_real (gt_split_lo (B (gt_b_index s r k c))))+
    Rabs (fp32_word_real (gt_split_hi (A (gt_a_index s r k))))*Rabs (fp32_word_real (gt_split_hi (B (gt_b_index s r k c))))<=
    stp_kappa*(Rabs x*Rabs y)+12*sg_tau*stp_magnitude /\
    sg_split_error (Rabs x) (Rabs y)<=stp_split_coefficient*(Rabs x*Rabs y)+6*sg_tau*stp_magnitude).
  { intros k K x y;destruct (Small k K) as [Sa Sb].
    apply Bool.andb_true_iff in Sa as [Sa _];apply Bool.andb_true_iff in Sb as [Sb _].
    destruct (sg_split_real _ (AValid _) Sa) as [Ra Ea];destruct (sg_split_real _ (BValid _) Sb) as [Rb Eb].
    pose proof (stp_small_real _ (AValid _) Sa) as Ma;pose proof (stp_small_real _ (BValid _) Sb) as Mb.
    split;[exact (stp_kept_term _ _ _ _ _ _ Ra Ea Rb Eb Ma Mb)|].
    apply stp_split_term;split;try apply Rabs_pos;assumption. }
  assert (Norm:IZR (sg_norm s A B kact r c)*bpow radix2 (-298)<=
    stp_kappa*stp_abs s A B kact r c+INR kact*(12*sg_tau*stp_magnitude)).
  { rewrite (stp_norm_real s A B kact r c Premises).
    unfold stp_abs;rewrite <-policy_sum_scale,<-policy_sum_const,<-policy_sum_plus.
    apply policy_sum_le;intros k K;rewrite Rabs_mult;exact (proj1 (Each k K)). }
  assert (Split:sg_split_total s A B kact r c<=stp_split_coefficient*stp_abs s A B kact r c+INR kact*(6*sg_tau*stp_magnitude)).
  { unfold sg_split_total,stp_abs;rewrite <-policy_sum_scale,<-policy_sum_const,<-policy_sum_plus.
    apply policy_sum_le;intros k K;rewrite Rabs_mult;exact (proj2 (Each k K)). }
  pose proof (stp_growth_nonneg (stp_allowances kact)) as G0.
  assert (Scaled:stp_growth (stp_allowances kact)*(IZR (sg_norm s A B kact r c)*bpow radix2 (-298)+stp_flush)<=
    stp_growth (stp_allowances kact)*(stp_kappa*stp_abs s A B kact r c+INR kact*(12*sg_tau*stp_magnitude)+stp_flush))
    by (apply Rmult_le_compat_l;lra).
  unfold stp_alpha,stp_beta;lra.
Qed.

(** A guarded output: the native word. *)
Theorem stp_guarded_envelope : forall s t A B kact tile rho gam native value,
  sg_shape_validb s=true -> sg_tile_validb s t=true -> tc_words_valid A -> tc_words_valid B -> sg_words_split_ok A -> sg_words_split_ok B ->
  sg_guardb s t A B kact tile=true -> (rho<gt_bm t)%nat -> (gam<gt_bn t)%nat -> (kact<=sg_kact_limit)%nat ->
  a100_mma_tf32_numerical_conformance native ->
  sg_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8)
    (seq 0 (sg_instructions kact)) 0 value ->
  let r:=(gt_row_base s t tile+rho)%nat in let c:=(gt_col_base s t tile+gam)%nat in
  policy_finite value /\
  Rabs (fp32_word_real value-sg_exact s A B kact r c)<=stp_alpha kact*stp_abs s A B kact r c+stp_beta kact.
Proof.
  intros s t A B kact tile rho gam native value ShapeValid TileValid AValid BValid ASplit BSplit Guard Rho Gam Limit Conforming Chain r c.
  destruct (sg_guarded_policy s t A B kact tile rho gam native value ShapeValid TileValid AValid BValid ASplit BSplit Guard Rho Gam Limit
    Conforming Chain) as [units [Units Bound]].
  assert (Premises:sg_policy_premises s A B kact r c).
  { exact (conj (sg_split_arith_of s ShapeValid) (conj AValid (conj BValid
      (conj (sg_source_small s t A B kact tile rho gam ShapeValid TileValid AValid BValid Guard Rho Gam Limit) Limit)))). }
  split;[split;[exact (finite_units_valid _ _ _ Units)|exact (proj1 (fp32_units_real _ _ Units))]|].
  pose proof (stp_tc_budget_real (sg_instructions kact*10) (sg_norm s A B kact r c)) as Tc.
  pose proof (stp_closed_envelope s A B kact r c Premises) as Closed;unfold stp_allowances in Closed.
  fold r c in Bound;lra.
Qed.

(** An output of a tile that fails the guard: the source word. *)
Theorem stp_source_envelope : forall s A B kact r c,sg_policy_premises s A B kact r c ->
  policy_finite (gt_chain s A B kact r c) /\
  Rabs (fp32_word_real (gt_chain s A B kact r c)-sg_exact s A B kact r c)<=stp_alpha kact*stp_abs s A B kact r c+stp_beta kact.
Proof.
  intros s A B kact r c Premises.
  destruct (sg_source_policy s A B kact r c Premises) as [units [Units Bound]].
  split;[split;[exact (finite_units_valid _ _ _ Units)|exact (proj1 (fp32_units_real _ _ Units))]|].
  assert (T0:(0<=sg_norm s A B kact r c)%Z) by (unfold sg_norm;pose proof (zsum_abs (3*kact) (sg_term s A B r c));lia).
  pose proof (stp_source_le_tc kact (sg_norm s A B kact r c) T0) as Source.
  pose proof (stp_closed_envelope s A B kact r c Premises) as Closed;unfold stp_allowances in Closed.
  lra.
Qed.

(** ** Every published word of a finished run *)
Theorem stp_finished_outputs : forall native s t A B rows kact grid state,
  a100_mma_tf32_numerical_conformance native -> sg_shape_validb s=true -> sg_tile_validb s t=true ->
  (rows<=gt_rows_cap s)%nat -> (0<grid)%nat -> tc_words_valid A -> tc_words_valid B -> sg_words_split_ok A -> sg_words_split_ok B -> (kact<=sg_kact_limit)%nat ->
  sg_run_inv native s t A B rows kact grid state -> sg_finished s t rows grid state ->
  forall idx,(idx<rows*gt_columns s)%nat ->
  let r:=(idx/gt_columns s)%nat in let c:=(idx mod gt_columns s)%nat in
  (forall k,(k<kact)%nat -> sg_smallb (A (gt_a_index s r k))=true /\ sg_smallb (B (gt_b_index s r k c))=true) ->
  exists v,sg_log_word (sg_log state) idx=Some v /\ policy_finite v /\
    Rabs (fp32_word_real v-sg_exact s A B kact r c)<=stp_alpha kact*stp_abs s A B kact r c+stp_beta kact.
Proof.
  intros native s t A B rows kact grid state Conforming ShapeValid TileValid RowsCap GridPositive AValid BValid ASplit BSplit Limit Inv Done
    idx Bound r c Small.
  pose proof (sg_finished_permutation native s t A B rows kact grid TileValid RowsCap GridPositive state Inv Done) as Perm.
  assert (In idx (map fst (sg_log state))) as Listed by (apply (Permutation_in _ (Permutation_sym Perm)),in_seq;lia).
  apply in_map_iff in Listed as [[i v] [E Member]];cbn in E;subst i.
  assert (Word:sg_log_word (sg_log state) idx=Some v).
  { pose proof (sgi_nodup _ _ _ _ _ _ _ _ _ Inv) as Distinct;clear -Distinct Member.
    induction (sg_log state) as [|[i u] log IH];[destruct Member|].
    cbn [map fst] in Distinct;apply NoDup_cons_iff in Distinct as [Fresh Distinct].
    cbn [sg_log_word];destruct Member as [Same|Member].
    - injection Same as -> ->;rewrite Nat.eqb_refl;reflexivity.
    - destruct (Nat.eqb_spec i idx) as [->|Other];[|exact (IH Member Distinct)].
      exfalso;apply Fresh,in_map_iff;exists (idx,v);split;[reflexivity|exact Member]. }
  exists v;split;[exact Word|].
  destruct (sgi_sound _ _ _ _ _ _ _ _ _ Inv idx v Member) as [_ [_ [V [Values ->]]]].
  destruct (sg_tile_outputs_complete native s t A B rows kact grid TileValid RowsCap GridPositive idx V Bound) as [Tile [Rho [Gam Out]]].
  set (tile:=sg_out_tile s t idx) in *.
  set (rho:=sg_out_rho s t idx) in *;set (gam:=sg_out_gam s t idx) in *.
  destruct (sg_tile_outputs_member native s t A B rows kact grid TileValid RowsCap GridPositive _ _ _ _ Out) as [rho' [gam' [Rho' [Gam' [Owned [Idx Val]]]]]].
  pose proof (sg_n_positive native s t A B rows kact grid TileValid RowsCap GridPositive) as N0.
  destruct (gt_col_window s t (sg_geometry_of s t TileValid) tile) as [_ Cw].
  assert (Cl:(gt_col_base s t tile+gam'<gt_columns s)%nat) by lia.
  assert (Ed:(idx/gt_columns s*gt_columns s+idx mod gt_columns s=
    (gt_row_base s t tile+rho')*gt_columns s+(gt_col_base s t tile+gam'))%nat)
    by (rewrite <-Idx;pose proof (Nat.div_mod_eq idx (gt_columns s));lia).
  destruct (gt_rep (gt_columns s) _ _ _ _ (Nat.mod_upper_bound idx (gt_columns s) ltac:(lia)) Cl Ed) as [Rr Cc].
  fold r c in Rr,Cc.
  rewrite Val.
  specialize (Values rho' gam' Rho' Gam' Owned).
  rewrite Rr,Cc in Small|-*.
  destruct (sg_guardb s t A B kact tile) eqn:Guard.
  - exact (stp_guarded_envelope s t A B kact tile rho' gam' native (V rho' gam') ShapeValid TileValid AValid BValid ASplit BSplit Guard
      Rho' Gam' Limit Conforming Values).
  - rewrite Values.
    exact (stp_source_envelope s A B kact _ _ (conj (sg_split_arith_of s ShapeValid) (conj AValid (conj BValid (conj Small Limit))))).
Qed.

(** ** #7: one chain of K = 64 *)
Lemma stp_inr : forall n,INR n=IZR (Z.of_nat n).
Proof. exact INR_IZR_INZ. Qed.

Lemma stp_growth_upper : forall m,INR m*/8388608<1 -> stp_growth m<=INR m*/8388608/(1-INR m*/8388608).
Proof. intros m M;unfold stp_growth;apply policy_gamma_bound;lra. Qed.

Lemma stp_constants : stp_kappa<=1002/1000 /\ stp_split_coefficient<=72/100000000 /\
  sg_tau*stp_magnitude<=/1000000000000000000000000 /\ stp_flush<=/1000000000000000000000000000000.
Proof.
  unfold stp_kappa,stp_split_coefficient,sg_delta,sg_tau,stp_magnitude,stp_flush.
  rewrite <-bpow_plus;replace (-137+56)%Z with (-81)%Z by reflexivity.
  change (bpow radix2 (-81)) with (/2417851639229258349412352).
  change (bpow radix2 (-298)) with (/IZR (2^298)).
  replace (8388608*(IZR (2^172)+1)*/IZR (2^298)) with (IZR (8388608*(2^172+1))*/IZR (2^298))
    by (rewrite mult_IZR,plus_IZR;reflexivity).
  vm_compute (8388608*(2^172+1))%Z;vm_compute (2^298)%Z.
  repeat split;lra.
Qed.

Lemma stp_k64_growth : stp_growth (stp_allowances 64)<=240/8388368.
Proof.
  replace (stp_allowances 64) with 240%nat by reflexivity.
  assert (I:INR 240=240) by (rewrite stp_inr;reflexivity).
  pose proof (stp_growth_upper 240 ltac:(rewrite I;lra)) as G;rewrite I in G.
  replace (240*/8388608/(1-240*/8388608)) with (240/8388368) in G by field;exact G.
Qed.

Lemma stp_k64_constants : stp_alpha 64<=294/10000000 /\ stp_beta 64<=/1000000000000000000000.
Proof.
  pose proof stp_k64_growth as G;pose proof (stp_growth_nonneg (stp_allowances 64)) as G0.
  destruct stp_constants as [K [Cs [Tm F]]].
  pose proof stp_flush_nonneg as F0.
  assert (T0:0<=sg_tau*stp_magnitude) by (destruct stp_tau_small;apply Rmult_le_pos;lra).
  assert (I:INR 64=64) by (rewrite stp_inr;reflexivity).
  unfold stp_alpha,stp_beta;rewrite I.
  split.
  - unfold stp_kappa,stp_split_coefficient,sg_delta in *.
    assert (stp_growth (stp_allowances 64)*((1+/2048)*(1+/2048)*(1+2*/2048))<=240/8388368*((1+/2048)*(1+/2048)*(1+2*/2048)))
      by (apply Rmult_le_compat_r;lra).
    lra.
  - assert (stp_growth (stp_allowances 64)*(64*(12*sg_tau*stp_magnitude)+stp_flush)<=240/8388368*(64*(12*sg_tau*stp_magnitude)+stp_flush))
      by (apply Rmult_le_compat_r;lra).
    lra.
Qed.

(** The non-negative input domain of #7: the 64 A words and the 64 B words of
    the output are finite FP32 words in [[0, 2^55]]. *)
Definition stp_nonnegative_domain s (A B:nat->Z) kact r c :=
  forall k,(k<kact)%nat ->
    policy_finite (A (gt_a_index s r k)) /\ policy_finite (B (gt_b_index s r k c)) /\
    0<=sg_x s A r k<=bpow radix2 55 /\ 0<=sg_y s B r c k<=bpow radix2 55.

Lemma stp_domain_small : forall s A B kact r c,stp_nonnegative_domain s A B kact r c ->
  forall k,(k<kact)%nat -> sg_smallb (A (gt_a_index s r k))=true /\ sg_smallb (B (gt_b_index s r k c))=true.
Proof.
  intros s A B kact r c Domain k K;destruct (Domain k K) as [Fa [Fb [Xa Yb]]].
  unfold sg_x,sg_y in *.
  split;apply stp_small_of_real;try assumption;rewrite Rabs_pos_eq;lra.
Qed.

Lemma stp_domain_abs : forall s A B kact r c,stp_nonnegative_domain s A B kact r c ->
  stp_abs s A B kact r c=sg_exact s A B kact r c /\ 0<=sg_exact s A B kact r c.
Proof.
  intros s A B kact r c Domain.
  assert (Same:stp_abs s A B kact r c=sg_exact s A B kact r c).
  { unfold stp_abs,sg_exact;apply policy_sum_ext;intros k K.
    destruct (Domain k K) as [_ [_ [Xa Yb]]];apply Rabs_pos_eq;nra. }
  split;[exact Same|rewrite <-Same;apply policy_sum_nonneg;intros;apply Rabs_pos].
Qed.

(** #7: every published word meets [allclose(atol = rtol = 1e-4)] against the exact product. *)
Theorem stp_k64_nonnegative : forall native s t A B rows grid actions state,
  a100_mma_tf32_numerical_conformance native -> sg_shape_validb s=true -> sg_tile_validb s t=true ->
  (rows<=gt_rows_cap s)%nat -> (0<grid)%nat -> tc_words_valid A -> tc_words_valid B -> sg_words_split_ok A -> sg_words_split_ok B ->
  sg_run native s t A B rows 64 grid actions sg_initial state -> sg_finished s t rows grid state ->
  forall idx,(idx<rows*gt_columns s)%nat ->
  let r:=(idx/gt_columns s)%nat in let c:=(idx mod gt_columns s)%nat in
  stp_nonnegative_domain s A B 64 r c ->
  exists v,sg_log_word (sg_log state) idx=Some v /\ policy_finite v /\
    Rabs (fp32_word_real v-sg_exact s A B 64 r c)<=294/10000000*sg_exact s A B 64 r c+/1000000000000000000000 /\
    Rabs (fp32_word_real v-sg_exact s A B 64 r c)<=/10000+/10000*Rabs (sg_exact s A B 64 r c).
Proof.
  intros native s t A B rows grid actions state Conforming ShapeValid TileValid RowsCap GridPositive AValid BValid ASplit BSplit Run Done
    idx Bound r c Domain.
  pose proof (sg_run_inv_preserved native s t A B rows 64 grid TileValid RowsCap GridPositive actions sg_initial state
    (sg_initial_inv native s t A B rows 64 grid TileValid RowsCap GridPositive) Run) as Inv.
  destruct (stp_finished_outputs native s t A B rows 64 grid state Conforming ShapeValid TileValid RowsCap GridPositive
    AValid BValid ASplit BSplit ltac:(apply Nat.leb_le;vm_compute;reflexivity) Inv Done idx Bound (stp_domain_small s A B 64 r c Domain))
    as [v [Word [Finite Error]]].
  exists v;split;[exact Word|split;[exact Finite|]].
  destruct (stp_domain_abs s A B 64 r c Domain) as [Same P0].
  destruct stp_k64_constants as [Alpha Beta].
  fold r c in Error;rewrite Same in Error;rewrite (Rabs_pos_eq (sg_exact s A B 64 r c)) by exact P0.
  assert (stp_alpha 64*sg_exact s A B 64 r c<=294/10000000*sg_exact s A B 64 r c) by (apply Rmult_le_compat_r;lra).
  split;lra.
Qed.

(** ** #2 and #6: split-K over [S] slices of [KS] *)
(** The partials stage: the #425 batched layout over [K = S*KS] with the split-TF32 body. *)
Definition stp_stage_shape (M N KS Sl:nat) : gt_shape :=
  {|gt_rows_cap:=Sl*M;gt_columns:=N;gt_pitch:=Sl*KS;gt_arith:=GtSplitTf32;gt_operands:=split_stage_layout M N (Sl*KS) Sl;
    gt_mask:=GtMaskNone|}.

Lemma stp_stage_valid : forall M N KS Sl,sg_shape_validb (stp_stage_shape M N KS Sl)=true.
Proof. reflexivity. Qed.

(** Workspace row [q*M + i] reads row [i] of A and column [c] of B at the positions [q*KS + k] of slice [q]. *)
Lemma stp_stage_indices : forall M N KS Sl q i k c,(i<M)%nat -> (0<Sl)%nat ->
  gt_a_index (stp_stage_shape M N KS Sl) (q*M+i) k=(i*(Sl*KS)+(q*KS+k))%nat /\
  gt_b_index (stp_stage_shape M N KS Sl) (q*M+i) k c=((q*KS+k)*N+c)%nat.
Proof.
  intros M N KS Sl q i k c I S0.
  assert (KD:(Sl*KS/Sl=KS)%nat) by (rewrite Nat.mul_comm;apply Nat.div_mul;lia).
  unfold gt_a_index,gt_b_index,gt_b_inner;cbn [stp_stage_shape split_stage_layout gt_operands gt_a_transposed gt_a_batched
    gt_a_batch_stride gt_batch_rows gt_batch_stride gt_b_transposed gt_pitch gt_columns].
  rewrite KD.
  destruct M as [|M'];[lia|].
  assert (D:((q*S M'+i)/S M'=q)%nat) by (rewrite Nat.div_add_l by lia;rewrite Nat.div_small by lia;lia).
  assert (R:((q*S M'+i) mod S M'=i)%nat) by (rewrite Nat.add_comm,Nat.Div0.mod_add;apply Nat.mod_small;lia).
  rewrite D,R;split;nia.
Qed.

(** The published workspace word of slice [q] of output [(i, c)], and the reduce stage. *)
Definition stp_workspace (state:sg_state) (M N i c q:nat) : Z :=
  match sg_log_word (sg_log state) ((q*M+i)*N+c)%nat with Some v=>v | None=>0%Z end.
Definition stp_reduce (state:sg_state) (M N Sl i c:nat) : Z :=
  policy_fold (fun q acc=>policy_add acc (stp_workspace state M N i c q)) 0%Z Sl.
Definition stp_product (A B:nat->Z) (K N i c:nat) := policy_sum K (fun k=>fp32_word_real (A (i*K+k)%nat)*fp32_word_real (B (k*N+c)%nat)).
Definition stp_product_abs (A B:nat->Z) (K N i c:nat) :=
  policy_sum K (fun k=>Rabs (fp32_word_real (A (i*K+k)%nat)*fp32_word_real (B (k*N+c)%nat))).

(** Each slice's envelope plus the rounding of the ordered fold of the [S] workspace words. *)
Theorem stp_splitk_bound : forall native M N KS Sl t A B grid actions state i c,
  a100_mma_tf32_numerical_conformance native -> sg_tile_validb (stp_stage_shape M N KS Sl) t=true -> (0<grid)%nat ->
  tc_words_valid A -> tc_words_valid B -> sg_words_split_ok A -> sg_words_split_ok B -> (0<Sl)%nat -> (KS<=sg_kact_limit)%nat ->
  sg_run native (stp_stage_shape M N KS Sl) t A B (Sl*M) KS grid actions sg_initial state ->
  sg_finished (stp_stage_shape M N KS Sl) t (Sl*M) grid state ->
  (i<M)%nat -> (c<N)%nat ->
  (forall k,(k<Sl*KS)%nat -> policy_finite (A (i*(Sl*KS)+k)%nat) /\ policy_finite (B (k*N+c)%nat) /\
    Rabs (fp32_word_real (A (i*(Sl*KS)+k)%nat))<=bpow radix2 55 /\ Rabs (fp32_word_real (B (k*N+c)%nat))<=bpow radix2 55) ->
  (1+fp32_u)^Sl*(1+stp_alpha KS)*stp_product_abs A B (Sl*KS) N i c+(INR Sl+1)*(1+fp32_u)^Sl*stp_beta KS<=policy_overflow ->
  policy_finite (stp_reduce state M N Sl i c) /\
  Rabs (fp32_word_real (stp_reduce state M N Sl i c)-stp_product A B (Sl*KS) N i c)<=
    ((1+fp32_u)^Sl*(1+stp_alpha KS)-1)*stp_product_abs A B (Sl*KS) N i c+INR Sl*(1+fp32_u)^Sl*stp_beta KS.
Proof.
  intros native M N KS Sl t A B grid actions state i c Conforming TileValid GridPositive AValid BValid ASplit BSplit S0 Limit Run Done I C Domain Room.
  pose proof (sg_run_inv_preserved native (stp_stage_shape M N KS Sl) t A B (Sl*M) KS grid TileValid (le_n (Sl*M)) GridPositive
    actions sg_initial state (sg_initial_inv native (stp_stage_shape M N KS Sl) t A B (Sl*M) KS grid TileValid (le_n (Sl*M))
    GridPositive) Run) as Inv.
  set (s:=stp_stage_shape M N KS Sl) in *.
  assert (Slice:forall q,(q<Sl)%nat ->
    policy_finite (stp_workspace state M N i c q) /\
    Rabs (fp32_word_real (stp_workspace state M N i c q)-sg_exact s A B KS (q*M+i) c)<=
      stp_alpha KS*stp_abs s A B KS (q*M+i) c+stp_beta KS).
  { intros q Q.
    assert (Cols:gt_columns s=N) by reflexivity.
    assert (Rows1:(q*M+i+1<=Sl*M)%nat) by nia.
    assert (Idx:((q*M+i)*N+c<Sl*M*gt_columns s)%nat).
    { rewrite Cols;assert (((q*M+i)+1)*N<=Sl*M*N)%nat by (apply Nat.mul_le_mono_r;exact Rows1);nia. }
    assert (Row:(((q*M+i)*N+c)/gt_columns s=q*M+i)%nat).
    { rewrite Cols,Nat.add_comm,Nat.div_add by lia;rewrite Nat.div_small by lia;lia. }
    assert (Col:(((q*M+i)*N+c) mod gt_columns s=c)%nat).
    { rewrite Cols,Nat.add_comm,Nat.Div0.mod_add;apply Nat.mod_small;lia. }
    assert (Small:forall k,(k<KS)%nat -> sg_smallb (A (gt_a_index s (q*M+i) k))=true /\ sg_smallb (B (gt_b_index s (q*M+i) k c))=true).
    { intros k K;destruct (stp_stage_indices M N KS Sl q i k c I S0) as [Ia Ib];fold s in Ia,Ib;rewrite Ia,Ib.
      assert (Kq:(q*KS+k<Sl*KS)%nat) by nia.
      destruct (Domain (q*KS+k)%nat Kq) as [Fa [Fb [Ma Mb]]].
      split;apply stp_small_of_real;assumption. }
    pose proof (stp_finished_outputs native s t A B (Sl*M) KS grid state Conforming (stp_stage_valid M N KS Sl) TileValid
      ltac:(cbn [s stp_stage_shape gt_rows_cap];lia) GridPositive AValid BValid ASplit BSplit Limit Inv Done ((q*M+i)*N+c)%nat Idx) as Out.
    cbv zeta in Out;rewrite Row,Col in Out.
    destruct (Out Small) as [v [Word [Finite Error]]].
    unfold stp_workspace;rewrite Word;split;[exact Finite|exact Error]. }
  (* the slices in terms of the flat K positions *)
  assert (Exact:forall q,(q<Sl)%nat -> sg_exact s A B KS (q*M+i) c=
    policy_sum KS (fun k=>fp32_word_real (A (i*(Sl*KS)+(q*KS+k))%nat)*fp32_word_real (B ((q*KS+k)*N+c)%nat))).
  { intros q Q;unfold sg_exact,sg_x,sg_y;apply policy_sum_ext;intros k K.
    destruct (stp_stage_indices M N KS Sl q i k c I S0) as [Ia Ib];fold s in Ia,Ib;rewrite Ia,Ib;reflexivity. }
  assert (Abs:forall q,(q<Sl)%nat -> stp_abs s A B KS (q*M+i) c=
    policy_sum KS (fun k=>Rabs (fp32_word_real (A (i*(Sl*KS)+(q*KS+k))%nat)*fp32_word_real (B ((q*KS+k)*N+c)%nat)))).
  { intros q Q;unfold stp_abs,sg_x,sg_y;apply policy_sum_ext;intros k K.
    destruct (stp_stage_indices M N KS Sl q i k c I S0) as [Ia Ib];fold s in Ia,Ib;rewrite Ia,Ib;reflexivity. }
  assert (Flat:stp_product A B (Sl*KS) N i c=policy_sum Sl (fun q=>sg_exact s A B KS (q*M+i) c)).
  { unfold stp_product;rewrite policy_sum_split;apply policy_sum_ext;intros q Q;rewrite (Exact q Q);reflexivity. }
  assert (FlatAbs:stp_product_abs A B (Sl*KS) N i c=policy_sum Sl (fun q=>stp_abs s A B KS (q*M+i) c)).
  { unfold stp_product_abs;rewrite policy_sum_split;apply policy_sum_ext;intros q Q;rewrite (Abs q Q);reflexivity. }
  assert (A0:0<=stp_alpha KS).
  { unfold stp_alpha,stp_kappa,stp_split_coefficient,sg_delta;pose proof (stp_growth_nonneg (stp_allowances KS)).
    assert (0<=stp_growth (stp_allowances KS)*((1+/2048)*(1+/2048)*(1+2*/2048))) by (apply Rmult_le_pos;lra);lra. }
  assert (B0:0<=stp_beta KS).
  { unfold stp_beta;destruct stp_tau_small as [T0 _];pose proof (stp_growth_nonneg (stp_allowances KS)) as G0.
    pose proof stp_flush_nonneg;pose proof (pos_INR KS).
    assert (0<=sg_tau*stp_magnitude) by (unfold stp_magnitude;apply Rmult_le_pos;[lra|apply bpow_ge_0]).
    assert (0<=INR KS*(12*sg_tau*stp_magnitude)) by (apply Rmult_le_pos;lra).
    assert (0<=INR KS*(6*sg_tau*stp_magnitude)) by (apply Rmult_le_pos;lra).
    assert (0<=stp_growth (stp_allowances KS)*(INR KS*(12*sg_tau*stp_magnitude)+stp_flush)) by (apply Rmult_le_pos;lra).
    lra. }
  rewrite FlatAbs in Room|-*;rewrite Flat.
  apply (policy_add_fold_error (stp_workspace state M N i c) (fun q=>sg_exact s A B KS (q*M+i) c)
    (fun q=>stp_abs s A B KS (q*M+i) c) (stp_alpha KS) (stp_beta KS) Sl A0 B0).
  - intros q Q;exact (proj1 (Slice q Q)).
  - intros q _;apply policy_sum_abs_le;intros;unfold sg_x,sg_y;rewrite Rabs_mult;lra.
  - intros q Q;exact (proj2 (Slice q Q)).
  - exact Room.
Qed.

(** The constants at [KS = 1024]. *)
Lemma stp_k1024_growth : stp_growth (stp_allowances 1024)<=3840/8384768.
Proof.
  replace (stp_allowances 1024) with 3840%nat by (vm_compute;reflexivity).
  assert (I:INR 3840=3840) by (rewrite stp_inr;reflexivity).
  pose proof (stp_growth_upper 3840 ltac:(rewrite I;lra)) as G;rewrite I in G.
  replace (3840*/8388608/(1-3840*/8388608)) with (3840/8384768) in G by field;exact G.
Qed.

Lemma stp_k1024_constants : stp_alpha 1024<=4595839/10000000000 /\ stp_beta 1024<=/100000000000000000000.
Proof.
  pose proof stp_k1024_growth as G;pose proof (stp_growth_nonneg (stp_allowances 1024)) as G0.
  destruct stp_constants as [K [Cs [Tm F]]].
  pose proof stp_flush_nonneg as F0.
  assert (T0:0<=sg_tau*stp_magnitude) by (destruct stp_tau_small;apply Rmult_le_pos;lra).
  assert (I:INR 1024=1024) by (rewrite stp_inr;reflexivity).
  unfold stp_alpha,stp_beta;rewrite I.
  split.
  - unfold stp_kappa,stp_split_coefficient,sg_delta in *.
    assert (stp_growth (stp_allowances 1024)*((1+/2048)*(1+/2048)*(1+2*/2048))<=3840/8384768*((1+/2048)*(1+/2048)*(1+2*/2048)))
      by (apply Rmult_le_compat_r;lra).
    lra.
  - assert (stp_growth (stp_allowances 1024)*(1024*(12*sg_tau*stp_magnitude)+stp_flush)<=3840/8384768*(1024*(12*sg_tau*stp_magnitude)+stp_flush))
      by (apply Rmult_le_compat_r;lra).
    lra.
Qed.

Lemma stp_fold_growth : forall Sl,INR Sl*fp32_u<1 -> (1+fp32_u)^Sl<=1+INR Sl*fp32_u/(1-INR Sl*fp32_u).
Proof. intros Sl S;pose proof (policy_gamma_bound fp32_u Sl ltac:(pose proof policy_u_range;lra) S);lra. Qed.

(** The split-K bound on non-negative words, for a given [S] and [KS = 1024]:
    [c_S] bounds [(1+u)^S (1+stp_alpha 1024) - 1]. *)
Lemma stp_splitk_nonnegative : forall native M N Sl t A B grid actions state i c (gS cS:R),
  a100_mma_tf32_numerical_conformance native -> sg_tile_validb (stp_stage_shape M N 1024 Sl) t=true -> (0<grid)%nat ->
  tc_words_valid A -> tc_words_valid B -> sg_words_split_ok A -> sg_words_split_ok B -> (0<Sl)%nat ->
  sg_run native (stp_stage_shape M N 1024 Sl) t A B (Sl*M) 1024 grid actions sg_initial state ->
  sg_finished (stp_stage_shape M N 1024 Sl) t (Sl*M) grid state ->
  (i<M)%nat -> (c<N)%nat ->
  (forall k,(k<Sl*1024)%nat -> policy_finite (A (i*(Sl*1024)+k)%nat) /\ policy_finite (B (k*N+c)%nat) /\
    0<=fp32_word_real (A (i*(Sl*1024)+k)%nat)<=bpow radix2 55 /\ 0<=fp32_word_real (B (k*N+c)%nat)<=bpow radix2 55) ->
  stp_product A B (Sl*1024) N i c<=bpow radix2 120 ->
  (1+fp32_u)^Sl<=gS -> gS<=2 -> INR Sl<=1000 -> gS*(1+4595839/10000000000)-1<=cS ->
  policy_finite (stp_reduce state M N Sl i c) /\
  Rabs (fp32_word_real (stp_reduce state M N Sl i c)-stp_product A B (Sl*1024) N i c)<=
    cS*stp_product A B (Sl*1024) N i c+/10000000000000000.
Proof.
  intros native M N Sl t A B grid actions state i c gS cS Conforming TileValid GridPositive AValid BValid ASplit BSplit S0 Inv Done I C Domain Total
    Gs G2 Sn Cs.
  assert (Same:stp_product_abs A B (Sl*1024) N i c=stp_product A B (Sl*1024) N i c).
  { unfold stp_product_abs,stp_product;apply policy_sum_ext;intros k K.
    destruct (Domain k K) as [_ [_ [Xa Yb]]];apply Rabs_pos_eq;nra. }
  assert (P0:0<=stp_product A B (Sl*1024) N i c) by (rewrite <-Same;apply policy_sum_nonneg;intros;apply Rabs_pos).
  destruct stp_k1024_constants as [Alpha Beta].
  assert (A0:0<=stp_alpha 1024).
  { unfold stp_alpha,stp_kappa,stp_split_coefficient,sg_delta;pose proof (stp_growth_nonneg (stp_allowances 1024)).
    assert (0<=stp_growth (stp_allowances 1024)*((1+/2048)*(1+/2048)*(1+2*/2048))) by (apply Rmult_le_pos;lra);lra. }
  assert (B0:0<=stp_beta 1024).
  { unfold stp_beta;destruct stp_tau_small as [T0 _];pose proof (stp_growth_nonneg (stp_allowances 1024)) as G0.
    pose proof stp_flush_nonneg;pose proof (pos_INR 1024).
    assert (0<=sg_tau*stp_magnitude) by (unfold stp_magnitude;apply Rmult_le_pos;[lra|apply bpow_ge_0]).
    assert (0<=INR 1024*(12*sg_tau*stp_magnitude)) by (apply Rmult_le_pos;lra).
    assert (0<=INR 1024*(6*sg_tau*stp_magnitude)) by (apply Rmult_le_pos;lra).
    assert (0<=stp_growth (stp_allowances 1024)*(INR 1024*(12*sg_tau*stp_magnitude)+stp_flush)) by (apply Rmult_le_pos;lra).
    lra. }
  pose proof policy_u_range as U.
  assert (P1:1<=(1+fp32_u)^Sl) by (apply policy_pow_ge_one;lra).
  pose proof (pos_INR Sl) as SN.
  assert (Overflow:bpow radix2 120*4+1001*2*/100000000000000000000<=policy_overflow).
  { unfold policy_overflow;change (bpow radix2 120) with 1329227995784915872903807060280344576;lra. }
  assert (B120:0<bpow radix2 120) by apply bpow_gt_0.
  assert (Room:(1+fp32_u)^Sl*(1+stp_alpha 1024)*stp_product_abs A B (Sl*1024) N i c+(INR Sl+1)*(1+fp32_u)^Sl*stp_beta 1024<=
    policy_overflow).
  { rewrite Same.
    assert (E1:(1+fp32_u)^Sl*(1+stp_alpha 1024)<=4) by nra.
    assert (E2:(1+fp32_u)^Sl*(1+stp_alpha 1024)*stp_product A B (Sl*1024) N i c<=4*bpow radix2 120) by nra.
    assert (E3:(INR Sl+1)*(1+fp32_u)^Sl<=1001*2) by nra.
    assert (E4:(INR Sl+1)*(1+fp32_u)^Sl*stp_beta 1024<=1001*2*/100000000000000000000).
    { apply Rmult_le_compat;[nra|lra|exact E3|exact Beta]. }
    lra. }
  assert (Words:forall k,(k<Sl*1024)%nat -> policy_finite (A (i*(Sl*1024)+k)%nat) /\ policy_finite (B (k*N+c)%nat) /\
    Rabs (fp32_word_real (A (i*(Sl*1024)+k)%nat))<=bpow radix2 55 /\ Rabs (fp32_word_real (B (k*N+c)%nat))<=bpow radix2 55).
  { intros k K;destruct (Domain k K) as [Fa [Fb [Xa Yb]]].
    split;[exact Fa|split;[exact Fb|]];rewrite !Rabs_pos_eq;lra. }
  destruct (stp_splitk_bound native M N 1024 Sl t A B grid actions state i c Conforming TileValid GridPositive AValid BValid ASplit BSplit S0
    ltac:(apply Nat.leb_le;vm_compute;reflexivity) Inv Done I C Words Room) as [Finite Error].
  split;[exact Finite|].
  rewrite Same in Error.
  assert (Rel:((1+fp32_u)^Sl*(1+stp_alpha 1024)-1)*stp_product A B (Sl*1024) N i c<=cS*stp_product A B (Sl*1024) N i c).
  { apply Rmult_le_compat_r;[exact P0|].
    assert ((1+fp32_u)^Sl*(1+stp_alpha 1024)<=gS*(1+4595839/10000000000)) by (apply Rmult_le_compat;lra).
    lra. }
  assert (Abs:INR Sl*(1+fp32_u)^Sl*stp_beta 1024<=/10000000000000000).
  { assert (INR Sl*(1+fp32_u)^Sl<=1000*2) by nra.
    assert (INR Sl*(1+fp32_u)^Sl*stp_beta 1024<=1000*2*/100000000000000000000)
      by (apply Rmult_le_compat;[nra|lra|lra|exact Beta]).
    lra. }
  lra.
Qed.

(** #2: [S = 8] slices of [KS = 1024] (K = 8192). *)
Theorem stp_p2_nonnegative : forall native M N t A B grid actions state i c,
  a100_mma_tf32_numerical_conformance native -> sg_tile_validb (stp_stage_shape M N 1024 8) t=true -> (0<grid)%nat ->
  tc_words_valid A -> tc_words_valid B -> sg_words_split_ok A -> sg_words_split_ok B ->
  sg_run native (stp_stage_shape M N 1024 8) t A B (8*M) 1024 grid actions sg_initial state ->
  sg_finished (stp_stage_shape M N 1024 8) t (8*M) grid state ->
  (i<M)%nat -> (c<N)%nat ->
  (forall k,(k<8*1024)%nat -> policy_finite (A (i*(8*1024)+k)%nat) /\ policy_finite (B (k*N+c)%nat) /\
    0<=fp32_word_real (A (i*(8*1024)+k)%nat)<=bpow radix2 55 /\ 0<=fp32_word_real (B (k*N+c)%nat)<=bpow radix2 55) ->
  stp_product A B (8*1024) N i c<=bpow radix2 120 ->
  policy_finite (stp_reduce state M N 8 i c) /\
  Rabs (fp32_word_real (stp_reduce state M N 8 i c)-stp_product A B (8*1024) N i c)<=
    4601/10000000*stp_product A B (8*1024) N i c+/10000000000000000.
Proof.
  intros native M N t A B grid actions state i c Conforming TileValid GridPositive AValid BValid ASplit BSplit Inv Done I C Domain Total.
  assert (In:INR 8=8) by (rewrite stp_inr;reflexivity).
  pose proof (stp_fold_growth 8 ltac:(rewrite In,fp32_u_value;lra)) as G;rewrite In,fp32_u_value in G.
  apply (stp_splitk_nonnegative native M N 8 t A B grid actions state i c (1+8*/16777216/(1-8*/16777216)) (4601/10000000)
    Conforming TileValid GridPositive AValid BValid ASplit BSplit ltac:(lia) Inv Done I C Domain Total);
    [rewrite fp32_u_value;exact G|lra|rewrite In;lra|lra].
Qed.

(** #6: [S = 512] slices of [KS = 1024] (K = 524288). *)
Theorem stp_p6_nonnegative : forall native M N t A B grid actions state i c,
  a100_mma_tf32_numerical_conformance native -> sg_tile_validb (stp_stage_shape M N 1024 512) t=true -> (0<grid)%nat ->
  tc_words_valid A -> tc_words_valid B -> sg_words_split_ok A -> sg_words_split_ok B ->
  sg_run native (stp_stage_shape M N 1024 512) t A B (512*M) 1024 grid actions sg_initial state ->
  sg_finished (stp_stage_shape M N 1024 512) t (512*M) grid state ->
  (i<M)%nat -> (c<N)%nat ->
  (forall k,(k<512*1024)%nat -> policy_finite (A (i*(512*1024)+k)%nat) /\ policy_finite (B (k*N+c)%nat) /\
    0<=fp32_word_real (A (i*(512*1024)+k)%nat)<=bpow radix2 55 /\ 0<=fp32_word_real (B (k*N+c)%nat)<=bpow radix2 55) ->
  stp_product A B (512*1024) N i c<=bpow radix2 120 ->
  policy_finite (stp_reduce state M N 512 i c) /\
  Rabs (fp32_word_real (stp_reduce state M N 512 i c)-stp_product A B (512*1024) N i c)<=
    4902/10000000*stp_product A B (512*1024) N i c+/10000000000000000.
Proof.
  intros native M N t A B grid actions state i c Conforming TileValid GridPositive AValid BValid ASplit BSplit Inv Done I C Domain Total.
  assert (In:INR 512=512) by (rewrite stp_inr;reflexivity).
  pose proof (stp_fold_growth 512 ltac:(rewrite In,fp32_u_value;lra)) as G;rewrite In,fp32_u_value in G.
  apply (stp_splitk_nonnegative native M N 512 t A B grid actions state i c (1+512*/16777216/(1-512*/16777216)) (4902/10000000)
    Conforming TileValid GridPositive AValid BValid ASplit BSplit ltac:(lia) Inv Done I C Domain Total);
    [rewrite fp32_u_value;exact G|lra|rewrite In;lra|lra].
Qed.

(** ** #16 and #18: split-K over a transposed A (#457) *)
(** The bound of [stp_splitk_bound] for any partials shape whose workspace row
    [q*M + i] reads, at slice position [k], the A word [ia i (q*KS+k)] and the
    B word [ib (q*KS+k) c]: each slice's envelope plus the ordered FP32 fold of
    the [S] workspace words. *)
Definition stp_iproduct (A B:nat->Z) (ia ib:nat->nat->nat) (K i c:nat) :=
  policy_sum K (fun k=>fp32_word_real (A (ia i k))*fp32_word_real (B (ib k c))).
Definition stp_iproduct_abs (A B:nat->Z) (ia ib:nat->nat->nat) (K i c:nat) :=
  policy_sum K (fun k=>Rabs (fp32_word_real (A (ia i k))*fp32_word_real (B (ib k c)))).

Theorem stp_splitk_bound_indexed : forall native s M N KS Sl t A B grid actions state i c (ia ib:nat->nat->nat),
  a100_mma_tf32_numerical_conformance native -> sg_shape_validb s=true -> sg_tile_validb s t=true ->
  gt_rows_cap s=(Sl*M)%nat -> gt_columns s=N -> (0<grid)%nat ->
  tc_words_valid A -> tc_words_valid B -> sg_words_split_ok A -> sg_words_split_ok B -> (0<Sl)%nat -> (KS<=sg_kact_limit)%nat ->
  sg_run native s t A B (Sl*M) KS grid actions sg_initial state ->
  sg_finished s t (Sl*M) grid state ->
  (i<M)%nat -> (c<N)%nat ->
  (forall q k,(q<Sl)%nat -> (k<KS)%nat ->
    gt_a_index s (q*M+i) k=ia i (q*KS+k)%nat /\ gt_b_index s (q*M+i) k c=ib (q*KS+k)%nat c) ->
  (forall k,(k<Sl*KS)%nat -> policy_finite (A (ia i k)) /\ policy_finite (B (ib k c)) /\
    Rabs (fp32_word_real (A (ia i k)))<=bpow radix2 55 /\ Rabs (fp32_word_real (B (ib k c)))<=bpow radix2 55) ->
  (1+fp32_u)^Sl*(1+stp_alpha KS)*stp_iproduct_abs A B ia ib (Sl*KS) i c+(INR Sl+1)*(1+fp32_u)^Sl*stp_beta KS<=policy_overflow ->
  policy_finite (stp_reduce state M N Sl i c) /\
  Rabs (fp32_word_real (stp_reduce state M N Sl i c)-stp_iproduct A B ia ib (Sl*KS) i c)<=
    ((1+fp32_u)^Sl*(1+stp_alpha KS)-1)*stp_iproduct_abs A B ia ib (Sl*KS) i c+INR Sl*(1+fp32_u)^Sl*stp_beta KS.
Proof.
  intros native s M N KS Sl t A B grid actions state i c ia ib Conforming ShapeValid TileValid Cap Cols GridPositive
    AValid BValid ASplit BSplit S0 Limit Run Done I C Indices Domain Room.
  assert (RowsCap:(Sl*M<=gt_rows_cap s)%nat) by (rewrite Cap;lia).
  pose proof (sg_run_inv_preserved native s t A B (Sl*M) KS grid TileValid RowsCap GridPositive
    actions sg_initial state (sg_initial_inv native s t A B (Sl*M) KS grid TileValid RowsCap GridPositive) Run) as Inv.
  assert (Slice:forall q,(q<Sl)%nat ->
    policy_finite (stp_workspace state M N i c q) /\
    Rabs (fp32_word_real (stp_workspace state M N i c q)-sg_exact s A B KS (q*M+i) c)<=
      stp_alpha KS*stp_abs s A B KS (q*M+i) c+stp_beta KS).
  { intros q Q.
    assert (Rows1:(q*M+i+1<=Sl*M)%nat) by nia.
    assert (Idx:((q*M+i)*N+c<Sl*M*gt_columns s)%nat).
    { rewrite Cols;assert (((q*M+i)+1)*N<=Sl*M*N)%nat by (apply Nat.mul_le_mono_r;exact Rows1);nia. }
    assert (Row:(((q*M+i)*N+c)/gt_columns s=q*M+i)%nat).
    { rewrite Cols,Nat.add_comm,Nat.div_add by lia;rewrite Nat.div_small by lia;lia. }
    assert (Col:(((q*M+i)*N+c) mod gt_columns s=c)%nat).
    { rewrite Cols,Nat.add_comm,Nat.Div0.mod_add;apply Nat.mod_small;lia. }
    assert (Small:forall k,(k<KS)%nat -> sg_smallb (A (gt_a_index s (q*M+i) k))=true /\ sg_smallb (B (gt_b_index s (q*M+i) k c))=true).
    { intros k K;destruct (Indices q k Q K) as [Ia Ib];rewrite Ia,Ib.
      assert (Kq:(q*KS+k<Sl*KS)%nat) by nia.
      destruct (Domain (q*KS+k)%nat Kq) as [Fa [Fb [Ma Mb]]].
      split;apply stp_small_of_real;assumption. }
    pose proof (stp_finished_outputs native s t A B (Sl*M) KS grid state Conforming ShapeValid TileValid
      RowsCap GridPositive AValid BValid ASplit BSplit Limit Inv Done ((q*M+i)*N+c)%nat Idx) as Out.
    cbv zeta in Out;rewrite Row,Col in Out.
    destruct (Out Small) as [v [Word [Finite Error]]].
    unfold stp_workspace;rewrite Word;split;[exact Finite|exact Error]. }
  (* the slices in terms of the flat K positions *)
  assert (Exact:forall q,(q<Sl)%nat -> sg_exact s A B KS (q*M+i) c=
    policy_sum KS (fun k=>fp32_word_real (A (ia i (q*KS+k)%nat))*fp32_word_real (B (ib (q*KS+k)%nat c)))).
  { intros q Q;unfold sg_exact,sg_x,sg_y;apply policy_sum_ext;intros k K.
    destruct (Indices q k Q K) as [Ia Ib];rewrite Ia,Ib;reflexivity. }
  assert (Abs:forall q,(q<Sl)%nat -> stp_abs s A B KS (q*M+i) c=
    policy_sum KS (fun k=>Rabs (fp32_word_real (A (ia i (q*KS+k)%nat))*fp32_word_real (B (ib (q*KS+k)%nat c))))).
  { intros q Q;unfold stp_abs,sg_x,sg_y;apply policy_sum_ext;intros k K.
    destruct (Indices q k Q K) as [Ia Ib];rewrite Ia,Ib;reflexivity. }
  assert (Flat:stp_iproduct A B ia ib (Sl*KS) i c=policy_sum Sl (fun q=>sg_exact s A B KS (q*M+i) c)).
  { unfold stp_iproduct;rewrite policy_sum_split;apply policy_sum_ext;intros q Q;rewrite (Exact q Q);reflexivity. }
  assert (FlatAbs:stp_iproduct_abs A B ia ib (Sl*KS) i c=policy_sum Sl (fun q=>stp_abs s A B KS (q*M+i) c)).
  { unfold stp_iproduct_abs;rewrite policy_sum_split;apply policy_sum_ext;intros q Q;rewrite (Abs q Q);reflexivity. }
  assert (A0:0<=stp_alpha KS).
  { unfold stp_alpha,stp_kappa,stp_split_coefficient,sg_delta;pose proof (stp_growth_nonneg (stp_allowances KS)).
    assert (0<=stp_growth (stp_allowances KS)*((1+/2048)*(1+/2048)*(1+2*/2048))) by (apply Rmult_le_pos;lra);lra. }
  assert (B0:0<=stp_beta KS).
  { unfold stp_beta;destruct stp_tau_small as [T0 _];pose proof (stp_growth_nonneg (stp_allowances KS)) as G0.
    pose proof stp_flush_nonneg;pose proof (pos_INR KS).
    assert (0<=sg_tau*stp_magnitude) by (unfold stp_magnitude;apply Rmult_le_pos;[lra|apply bpow_ge_0]).
    assert (0<=INR KS*(12*sg_tau*stp_magnitude)) by (apply Rmult_le_pos;lra).
    assert (0<=INR KS*(6*sg_tau*stp_magnitude)) by (apply Rmult_le_pos;lra).
    assert (0<=stp_growth (stp_allowances KS)*(INR KS*(12*sg_tau*stp_magnitude)+stp_flush)) by (apply Rmult_le_pos;lra).
    lra. }
  rewrite FlatAbs in Room|-*;rewrite Flat.
  apply (policy_add_fold_error (stp_workspace state M N i c) (fun q=>sg_exact s A B KS (q*M+i) c)
    (fun q=>stp_abs s A B KS (q*M+i) c) (stp_alpha KS) (stp_beta KS) Sl A0 B0).
  - intros q Q;exact (proj1 (Slice q Q)).
  - intros q _;apply policy_sum_abs_le;intros;unfold sg_x,sg_y;rewrite Rabs_mult;lra.
  - intros q Q;exact (proj2 (Slice q Q)).
  - exact Room.
Qed.

(** The partials stage of #16 ([bt = false]) and #18 ([bt = true]): the
    batched transposed A over [K = S*KS] (#457), with a batched B, transposed
    for #18 ([B[c*K + k]], batches [KS] apart), and the split-TF32 body. *)
Definition stp_t_stage_layout (M N KS Sl:nat) (bt:bool) : gt_layout :=
  {|gt_a_transposed:=true;gt_b_transposed:=bt;gt_b_pitch:=if bt then (Sl*KS)%nat else 0%nat;gt_batch_rows:=M;
    gt_batch_stride:=if bt then KS else (KS*N)%nat;gt_a_batched:=true;gt_a_batch_stride:=(KS*M)%nat;gt_batch_shift:=false|}.
Definition stp_t_stage_shape (M N KS Sl:nat) (bt:bool) : gt_shape :=
  {|gt_rows_cap:=Sl*M;gt_columns:=N;gt_pitch:=M;gt_arith:=GtSplitTf32;gt_operands:=stp_t_stage_layout M N KS Sl bt;
    gt_mask:=GtMaskNone|}.
(** The words of output [(i, c)] at position [k] of K: A [K, M], and B [K, N] or [N, K]. *)
Definition stp_t_a (M:nat) (i k:nat) : nat := (k*M+i)%nat.
Definition stp_t_b (N K:nat) (bt:bool) (k c:nat) : nat := if bt then (c*K+k)%nat else (k*N+c)%nat.

Lemma stp_t_stage_valid : forall M N KS Sl bt,sg_shape_validb (stp_t_stage_shape M N KS Sl bt)=true.
Proof. reflexivity. Qed.

(** Workspace row [q*M + i] reads column [i] of A and column [c] of B (row [c] when transposed) at the
    positions [q*KS + k] of slice [q]. *)
Lemma stp_t_stage_indices : forall M N KS Sl bt q i k c,(i<M)%nat ->
  gt_a_index (stp_t_stage_shape M N KS Sl bt) (q*M+i) k=stp_t_a M i (q*KS+k) /\
  gt_b_index (stp_t_stage_shape M N KS Sl bt) (q*M+i) k c=stp_t_b N (Sl*KS) bt (q*KS+k) c.
Proof.
  intros M N KS Sl bt q i k c I.
  unfold gt_a_index,gt_b_index,gt_b_inner,stp_t_a,stp_t_b;cbn [stp_t_stage_shape stp_t_stage_layout gt_operands
    gt_a_transposed gt_a_batched gt_a_batch_stride gt_batch_rows gt_batch_stride gt_b_transposed gt_b_pitch gt_pitch gt_columns].
  destruct M as [|M'];[lia|].
  assert (D:((q*S M'+i)/S M'=q)%nat) by (rewrite Nat.div_add_l by lia;rewrite Nat.div_small by lia;lia).
  assert (R:((q*S M'+i) mod S M'=i)%nat) by (rewrite Nat.add_comm,Nat.Div0.mod_add;apply Nat.mod_small;lia).
  rewrite D,R;destruct bt;split;nia.
Qed.

(** The split-K bound on non-negative words for a transposed A, for constants
    [aK] and [bK] of the slice length [KS]: [cS] bounds [(1+u)^S (1+aK) - 1]
    and [dS] bounds the absolute term. *)
Lemma stp_t_splitk_nonnegative : forall native M N KS Sl bt t A B grid actions state i c (aK bK gS cS dS:R),
  a100_mma_tf32_numerical_conformance native -> sg_tile_validb (stp_t_stage_shape M N KS Sl bt) t=true -> (0<grid)%nat ->
  tc_words_valid A -> tc_words_valid B -> sg_words_split_ok A -> sg_words_split_ok B -> (0<Sl)%nat -> (KS<=sg_kact_limit)%nat ->
  sg_run native (stp_t_stage_shape M N KS Sl bt) t A B (Sl*M) KS grid actions sg_initial state ->
  sg_finished (stp_t_stage_shape M N KS Sl bt) t (Sl*M) grid state ->
  (i<M)%nat -> (c<N)%nat ->
  (forall k,(k<Sl*KS)%nat -> policy_finite (A (stp_t_a M i k)) /\ policy_finite (B (stp_t_b N (Sl*KS) bt k c)) /\
    0<=fp32_word_real (A (stp_t_a M i k))<=bpow radix2 55 /\ 0<=fp32_word_real (B (stp_t_b N (Sl*KS) bt k c))<=bpow radix2 55) ->
  stp_iproduct A B (stp_t_a M) (stp_t_b N (Sl*KS) bt) (Sl*KS) i c<=bpow radix2 120 ->
  stp_alpha KS<=aK -> aK<=1 -> stp_beta KS<=bK -> bK<=1 ->
  (1+fp32_u)^Sl<=gS -> gS<=2 -> INR Sl<=1000 -> gS*(1+aK)-1<=cS -> INR Sl*gS*bK<=dS ->
  policy_finite (stp_reduce state M N Sl i c) /\
  Rabs (fp32_word_real (stp_reduce state M N Sl i c)-stp_iproduct A B (stp_t_a M) (stp_t_b N (Sl*KS) bt) (Sl*KS) i c)<=
    cS*stp_iproduct A B (stp_t_a M) (stp_t_b N (Sl*KS) bt) (Sl*KS) i c+dS.
Proof.
  intros native M N KS Sl bt t A B grid actions state i c aK bK gS cS dS Conforming TileValid GridPositive AValid BValid ASplit BSplit
    S0 Limit Run Done I C Domain Total Alpha A1 Beta B1 Gs G2 Sn Cs Ds.
  set (ia:=stp_t_a M) in *;set (ib:=stp_t_b N (Sl*KS) bt) in *.
  assert (Same:stp_iproduct_abs A B ia ib (Sl*KS) i c=stp_iproduct A B ia ib (Sl*KS) i c).
  { unfold stp_iproduct_abs,stp_iproduct;apply policy_sum_ext;intros k K.
    destruct (Domain k K) as [_ [_ [Xa Yb]]];apply Rabs_pos_eq;nra. }
  assert (P0:0<=stp_iproduct A B ia ib (Sl*KS) i c) by (rewrite <-Same;apply policy_sum_nonneg;intros;apply Rabs_pos).
  assert (A0:0<=stp_alpha KS).
  { unfold stp_alpha,stp_kappa,stp_split_coefficient,sg_delta;pose proof (stp_growth_nonneg (stp_allowances KS)).
    assert (0<=stp_growth (stp_allowances KS)*((1+/2048)*(1+/2048)*(1+2*/2048))) by (apply Rmult_le_pos;lra);lra. }
  assert (B0:0<=stp_beta KS).
  { unfold stp_beta;destruct stp_tau_small as [T0 _];pose proof (stp_growth_nonneg (stp_allowances KS)) as G0.
    pose proof stp_flush_nonneg;pose proof (pos_INR KS).
    assert (0<=sg_tau*stp_magnitude) by (unfold stp_magnitude;apply Rmult_le_pos;[lra|apply bpow_ge_0]).
    assert (0<=INR KS*(12*sg_tau*stp_magnitude)) by (apply Rmult_le_pos;lra).
    assert (0<=INR KS*(6*sg_tau*stp_magnitude)) by (apply Rmult_le_pos;lra).
    assert (0<=stp_growth (stp_allowances KS)*(INR KS*(12*sg_tau*stp_magnitude)+stp_flush)) by (apply Rmult_le_pos;lra).
    lra. }
  pose proof policy_u_range as U.
  assert (P1:1<=(1+fp32_u)^Sl) by (apply policy_pow_ge_one;lra).
  pose proof (pos_INR Sl) as SN.
  assert (Overflow:bpow radix2 120*4+1001*2<=policy_overflow).
  { unfold policy_overflow;change (bpow radix2 120) with 1329227995784915872903807060280344576;lra. }
  assert (B120:0<bpow radix2 120) by apply bpow_gt_0.
  assert (Room:(1+fp32_u)^Sl*(1+stp_alpha KS)*stp_iproduct_abs A B ia ib (Sl*KS) i c+(INR Sl+1)*(1+fp32_u)^Sl*stp_beta KS<=
    policy_overflow).
  { rewrite Same.
    assert (E1:(1+fp32_u)^Sl*(1+stp_alpha KS)<=4) by nra.
    assert (E2:(1+fp32_u)^Sl*(1+stp_alpha KS)*stp_iproduct A B ia ib (Sl*KS) i c<=4*bpow radix2 120) by nra.
    assert (E3:(INR Sl+1)*(1+fp32_u)^Sl<=1001*2) by nra.
    assert (E4:(INR Sl+1)*(1+fp32_u)^Sl*stp_beta KS<=1001*2*1).
    { apply Rmult_le_compat;[nra|lra|exact E3|lra]. }
    lra. }
  assert (Words:forall k,(k<Sl*KS)%nat -> policy_finite (A (ia i k)) /\ policy_finite (B (ib k c)) /\
    Rabs (fp32_word_real (A (ia i k)))<=bpow radix2 55 /\ Rabs (fp32_word_real (B (ib k c)))<=bpow radix2 55).
  { intros k K;destruct (Domain k K) as [Fa [Fb [Xa Yb]]].
    split;[exact Fa|split;[exact Fb|]];rewrite !Rabs_pos_eq;lra. }
  destruct (stp_splitk_bound_indexed native (stp_t_stage_shape M N KS Sl bt) M N KS Sl t A B grid actions state i c ia ib
    Conforming (stp_t_stage_valid M N KS Sl bt) TileValid eq_refl eq_refl GridPositive AValid BValid ASplit BSplit S0 Limit Run Done I C
    ltac:(intros q k _ _;exact (stp_t_stage_indices M N KS Sl bt q i k c I)) Words Room) as [Finite Error].
  split;[exact Finite|].
  rewrite Same in Error.
  assert (Rel:((1+fp32_u)^Sl*(1+stp_alpha KS)-1)*stp_iproduct A B ia ib (Sl*KS) i c<=cS*stp_iproduct A B ia ib (Sl*KS) i c).
  { apply Rmult_le_compat_r;[exact P0|].
    assert ((1+fp32_u)^Sl*(1+stp_alpha KS)<=gS*(1+aK)) by (apply Rmult_le_compat;lra).
    lra. }
  assert (AbsT:INR Sl*(1+fp32_u)^Sl*stp_beta KS<=dS).
  { assert (INR Sl*(1+fp32_u)^Sl*stp_beta KS<=INR Sl*gS*bK).
    { apply Rmult_le_compat;[nra|lra|apply Rmult_le_compat_l;lra|exact Beta]. }
    lra. }
  lra.
Qed.

(** The constants at [KS = 2048]. *)
Lemma stp_k2048_growth : stp_growth (stp_allowances 2048)<=7680/8380928.
Proof.
  replace (stp_allowances 2048) with 7680%nat by (vm_compute;reflexivity).
  assert (I:INR 7680=7680) by (rewrite stp_inr;reflexivity).
  pose proof (stp_growth_upper 7680 ltac:(rewrite I;lra)) as G;rewrite I in G.
  replace (7680*/8388608/(1-7680*/8388608)) with (7680/8380928) in G by field;exact G.
Qed.

Lemma stp_k2048_constants : stp_alpha 2048<=9188727/10000000000 /\ stp_beta 2048<=/10000000000000000000.
Proof.
  pose proof stp_k2048_growth as G;pose proof (stp_growth_nonneg (stp_allowances 2048)) as G0.
  destruct stp_constants as [K [Cs [Tm F]]].
  pose proof stp_flush_nonneg as F0.
  assert (T0:0<=sg_tau*stp_magnitude) by (destruct stp_tau_small;apply Rmult_le_pos;lra).
  assert (I:INR 2048=2048) by (rewrite stp_inr;reflexivity).
  unfold stp_alpha,stp_beta;rewrite I.
  split.
  - unfold stp_kappa,stp_split_coefficient,sg_delta in *.
    assert (stp_growth (stp_allowances 2048)*((1+/2048)*(1+/2048)*(1+2*/2048))<=7680/8380928*((1+/2048)*(1+/2048)*(1+2*/2048)))
      by (apply Rmult_le_compat_r;lra).
    lra.
  - assert (stp_growth (stp_allowances 2048)*(2048*(12*sg_tau*stp_magnitude)+stp_flush)<=7680/8380928*(2048*(12*sg_tau*stp_magnitude)+stp_flush))
      by (apply Rmult_le_compat_r;lra).
    lra.
Qed.

(** #16 ([bt = false]: A [K, M], B [K, N]) and #18 ([bt = true]: A [K, M], B [N, K]):
    [S = 4] slices of [KS = 2048] (K = 8192), on non-negative words. *)
Theorem stp_p16_p18_nonnegative : forall native M N bt t A B grid actions state i c,
  a100_mma_tf32_numerical_conformance native -> sg_tile_validb (stp_t_stage_shape M N 2048 4 bt) t=true -> (0<grid)%nat ->
  tc_words_valid A -> tc_words_valid B -> sg_words_split_ok A -> sg_words_split_ok B ->
  sg_run native (stp_t_stage_shape M N 2048 4 bt) t A B (4*M) 2048 grid actions sg_initial state ->
  sg_finished (stp_t_stage_shape M N 2048 4 bt) t (4*M) grid state ->
  (i<M)%nat -> (c<N)%nat ->
  (forall k,(k<4*2048)%nat -> policy_finite (A (stp_t_a M i k)) /\ policy_finite (B (stp_t_b N (4*2048) bt k c)) /\
    0<=fp32_word_real (A (stp_t_a M i k))<=bpow radix2 55 /\
    0<=fp32_word_real (B (stp_t_b N (4*2048) bt k c))<=bpow radix2 55) ->
  stp_iproduct A B (stp_t_a M) (stp_t_b N (4*2048) bt) (4*2048) i c<=bpow radix2 120 ->
  policy_finite (stp_reduce state M N 4 i c) /\
  Rabs (fp32_word_real (stp_reduce state M N 4 i c)-stp_iproduct A B (stp_t_a M) (stp_t_b N (4*2048) bt) (4*2048) i c)<=
    9192/10000000*stp_iproduct A B (stp_t_a M) (stp_t_b N (4*2048) bt) (4*2048) i c+/1000000000000000000.
Proof.
  intros native M N bt t A B grid actions state i c Conforming TileValid GridPositive AValid BValid ASplit BSplit Run Done I C Domain Total.
  assert (In:INR 4=4) by (rewrite stp_inr;reflexivity).
  pose proof (stp_fold_growth 4 ltac:(rewrite In,fp32_u_value;lra)) as G;rewrite In,fp32_u_value in G.
  destruct stp_k2048_constants as [Alpha Beta].
  apply (stp_t_splitk_nonnegative native M N 2048 4 bt t A B grid actions state i c (9188727/10000000000)
    (/10000000000000000000) (1+4*/16777216/(1-4*/16777216)) (9192/10000000) (/1000000000000000000)
    Conforming TileValid GridPositive AValid BValid ASplit BSplit ltac:(lia) ltac:(apply Nat.leb_le;vm_compute;reflexivity)
    Run Done I C Domain Total Alpha ltac:(lra) Beta ltac:(lra));
    [rewrite fp32_u_value;exact G|lra|rewrite In;lra|lra|rewrite In;lra].
Qed.

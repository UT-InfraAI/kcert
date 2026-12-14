(** * The whole-chain bound of the split-TF32 SDPA pipeline against the exact real attention (#441, #438).

    One output [(r, d)] of the pipeline of #438 is computed by
    1. [qk]: the split-TF32 tensor-core GEMM [S^_j] of the row [q] of Q and the rows [k_j] of K
       ([K = 1024]);
    2. [scale]: [X_j = S^_j * 2^-5], one strict FP32 product ([sdpa_scaled]);
    3. the six Softmax stages: [P^_j = softmax_output 16 16 2 1 X j] ([sdpa_probability]);
    4. [pv]: the split-TF32 tensor-core GEMM [O^_d] of [P^] and the column [v] of V ([K = 512]).

    The exact real attention is [o_d = sum_j p_j v_j] with [p = softmax(z)] and
    [z_j = (sum_k q_k k_jk) / 32] ([sdpa_exact]).

    Each GEMM stage is taken as its proved split-TF32 envelope ([sdpa_split_stage]): the conclusion of
    [sg_guarded_policy] under [a100_mma_tf32_numerical_conformance], restated over the stage's real
    operand sequences ([sdpa_guarded_stage]). Nothing about the hardware is assumed beyond that
    premise of [sg_guarded_policy].

    The proof composes:
    - [sdpa_stage_closed]: the integer envelope [tc_a100_budget] and the split error in closed form,
      [|value - sum x y| <= F(K) sum |x||y| + 2^-100], with [F(1024) <= 4.596e-4] and
      [F(512) <= 2.302e-4] ([sdpa_qk_factor_bound], [sdpa_pv_factor_bound]);
    - the scale product (relative [2^-24] plus [2^-150]), so [|X_j - z_j| <= Delta(smax)] for a row
      whose exact scores are at most [smax] ([sdpa_logit_delta]);
    - [sdpa_softmax_bound] (#426): [|P^_j - p^_j| <= 3.95e-5 p^_j + 2.2e-8] against [p^ = softmax(X)];
    - the Softmax perturbation lemma [sdpa_softmax_perturbation]: for logits perturbed by at most
      [Delta] in the max-norm and weights [v] in [[vmin, vmax]],
      [|sum_j (softmax(x)_j - softmax(z)_j) v_j| <= (e^Delta - 1)/(e^Delta + 1) (vmax - vmin)],
      that is [tanh(Delta/2)] times the range; [sdpa_shift_bound] bounds the factor by
      [Delta / (2 - Delta)];
    - the [pv] envelope on the perturbed probabilities.

    [sdpa_chain_error] is the result for every output of the pinned shape [[32, 32, 512, 1024]] over
    the non-negative [torch.rand] domain (every word of Q, K and V in [[0, 1]]):

      |O^_d - o_d| <= f + rho (o_d + f) + 512 alpha + F_pv ((1 + rho)(o_d + f) + 512 alpha) + 2^-100,
      f = Delta(smax)/(2 - Delta(smax)) * (vmax - vmin),

    with [rho = 3.95e-5], [alpha = 2.2e-8] and [F_pv = 2.302e-4] ([sdpa_chain_bound]).
    [sdpa_chain_apriori] evaluates it at [smax = 1024], [vmin = 0], [vmax = 1]:
    [|O^_d - o_d| <= 7.424e-3 + 2.7e-4 o_d], at most [75] times the evaluator's criterion
    [1e-4 + 1e-4 |o_d|] ([sdpa_chain_criterion]). The bound does not certify [atol = rtol = 1e-4]. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput FloatingApproxRounding
 FloatingExpApproxBound PolicySums PolicyOperations PolicyChains PolicyBracket.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm SplitTf32Gemm.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output.
From Kcert.Analyses.numerics Require Import SplitTf32Words SplitTf32Policy Tf32SourceChain.
From Kcert.Policies.kernelbench_softmax.online Require Import NumericalPolicy.
From Kcert.Policies.kernelbench_sdpa Require Import SoftmaxPolicy.
Open Scope R_scope.

(** ** The integer envelope in closed form *)
Lemma sdpa_div_real : forall a d:Z,(0<d)%Z -> IZR (a/d)<=IZR a/IZR d.
Proof.
 intros a d D.
 pose proof (Z.mul_div_le a d D) as M;apply IZR_le in M;rewrite mult_IZR in M.
 assert (0<IZR d) by (apply IZR_lt;lia).
 apply Rmult_le_reg_l with (IZR d);[lra|].
 replace (IZR d*(IZR a/IZR d)) with (IZR a) by (field;lra);exact M.
Qed.
Lemma sdpa_ceil_real : forall n d:Z,(0<d)%Z -> IZR (budget_ceil n d)<=IZR n/IZR d+1.
Proof.
 intros n d D;unfold budget_ceil.
 pose proof (sdpa_div_real (n+d-1) d D) as E;rewrite minus_IZR,plus_IZR in E.
 assert (P:0<IZR d) by (apply IZR_lt;lia).
 replace ((IZR n+IZR d-1)/IZR d) with (IZR n/IZR d+1-/IZR d) in E by (field;lra).
 pose proof (Rinv_0_lt_compat _ P);lra.
Qed.
(** [accumulation_error_budget] grows at most geometrically. *)
Theorem sdpa_budget_real : forall steps d noise norm,(0<d)%Z -> (0<=noise)%Z -> (0<=norm)%Z ->
 IZR (accumulation_error_budget steps d noise norm)<=((1+/IZR d)^steps-1)*(IZR norm+IZR d*(1+IZR noise)).
Proof.
 intros steps d noise norm D N T.
 assert (DP:0<IZR d) by (apply IZR_lt;lia).
 assert (NP:0<=IZR noise) by (apply IZR_le;lia).
 assert (TP:0<=IZR norm) by (apply IZR_le;lia).
 induction steps as [|n IH];[cbn;lra|].
 cbn [accumulation_error_budget].
 set (b:=accumulation_error_budget n d noise norm) in *.
 pose proof (sdpa_ceil_real (norm+b) d D) as C;rewrite plus_IZR in C.
 rewrite !plus_IZR;cbn [pow].
 set (p:=(1+/IZR d)^n) in *.
 set (K:=IZR norm+IZR d*(1+IZR noise)) in *.
 assert (E:(IZR norm+IZR b)/IZR d=IZR norm/IZR d+IZR b/IZR d) by (field;lra).
 assert (Kd:K/IZR d=IZR norm/IZR d+1+IZR noise) by (unfold K;field;lra).
 assert (Key:((1+/IZR d)*p-1)*K=(p-1)*K+(p-1)*K/IZR d+K/IZR d) by (field;lra).
 assert (B:IZR b/IZR d<=(p-1)*K/IZR d).
 { unfold Rdiv;apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;lra|exact IH]. }
 lra.
Qed.

(** ** The kept split products in real numbers *)
Definition sdpa_hi_bound X := X+sg_residual X.
Definition sdpa_lo_bound X := sg_residual X+sg_delta*sg_residual X+sg_tau.
Definition sdpa_kept_norm X Y := sdpa_lo_bound X*sdpa_hi_bound Y+sdpa_hi_bound X*sdpa_lo_bound Y+sdpa_hi_bound X*sdpa_hi_bound Y.

Lemma sdpa_split_parts : forall raw,floating_raw_valid Binary32 raw -> tc_smallb raw=true ->
 Rabs (fp32_word_real (gt_split_hi raw))<=sdpa_hi_bound (Rabs (fp32_word_real raw)) /\
 Rabs (fp32_word_real (gt_split_lo raw))<=sdpa_lo_bound (Rabs (fp32_word_real raw)).
Proof.
 intros raw Valid Small.
 destruct (sg_split_real raw Valid Small) as [R E].
 set (x:=fp32_word_real raw) in *;set (h:=fp32_word_real (gt_split_hi raw)) in *;
  set (l:=fp32_word_real (gt_split_lo raw)) in *.
 destruct sg_constants_positive as [D0 T0].
 split.
 - unfold sdpa_hi_bound;replace h with (x-(x-h)) by ring.
   eapply Rle_trans;[apply Rabs_triang|rewrite Rabs_Ropp;lra].
 - unfold sdpa_lo_bound;replace l with ((x-h)-(x-h-l)) by ring.
   eapply Rle_trans;[apply Rabs_triang|rewrite Rabs_Ropp].
   assert (sg_delta*Rabs (x-h)<=sg_delta*sg_residual (Rabs x)) by (apply Rmult_le_compat_l;lra).
   lra.
Qed.

(** The norm of the kept products (the [T] of [tc_a100_budget]) in real numbers. *)
Lemma sdpa_norm_real : forall s A B kact r c,sg_policy_premises s A B kact r c ->
 IZR (sg_norm s A B kact r c)*bpow radix2 (-298)<=
 policy_sum kact (fun k=>sdpa_kept_norm (Rabs (sg_x s A r k)) (Rabs (sg_y s B r c k))).
Proof.
 intros s A B kact r c Premises.
 unfold sg_norm;rewrite sg_izr_zsum,Rmult_comm,<-policy_sum_scale.
 rewrite (policy_sum_ext _ _ (fun t=>Rabs (fp32_word_real (sg_src_a s A r t)*fp32_word_real (sg_src_b s B r c t)))).
 2:{ intros t T;rewrite <-(sg_term_real s A B kact r c Premises t T),abs_IZR,Rabs_mult.
     rewrite (Rabs_pos_eq (bpow radix2 (-298))) by apply bpow_ge_0;ring. }
 rewrite sg_policy_sum_triple;apply policy_sum_le;intros k K.
 destruct Premises as [Split [AValid [BValid [Small Limit]]]].
 destruct (Small k K) as [Sa Sb].
 apply Bool.andb_true_iff in Sa as [Sa _];apply Bool.andb_true_iff in Sb as [Sb _].
 destruct (sdpa_split_parts _ (AValid _) Sa) as [Ha La];destruct (sdpa_split_parts _ (BValid _) Sb) as [Hb Lb].
 unfold sg_src_a,sg_src_b.
 destruct (sg_three_mod k 0 ltac:(lia)) as [M0 D0];destruct (sg_three_mod k 1 ltac:(lia)) as [M1 D1];
   destruct (sg_three_mod k 2 ltac:(lia)) as [M2 D2].
 rewrite Nat.add_0_r in M0,D0;rewrite M0,D0,M1,D1,M2,D2;cbn [sg_part_a sg_part_b Nat.eqb].
 unfold sdpa_kept_norm,sg_x,sg_y;rewrite !Rabs_mult.
 repeat apply Rplus_le_compat;apply Rmult_le_compat;try apply Rabs_pos;assumption.
Qed.

(** ** One split-TF32 stage in closed form *)
(** The proved envelope of one output, over the stage's real operand sequences [x] and [y]: the
    conclusion of [sg_guarded_policy] for some guarded output whose operands are [x] and [y]. *)
Definition sdpa_split_stage (value:Z) (x y:nat->R) kact : Prop :=
 exists s A B r c,sg_policy_premises s A B kact r c /\
  (forall k,(k<kact)%nat -> sg_x s A r k=x k /\ sg_y s B r c k=y k) /\
  policy_finite value /\
  Rabs (fp32_word_real value-sg_exact s A B kact r c)<=
   IZR (tc_a100_budget (sg_instructions kact*10) (sg_norm s A B kact r c))*bpow radix2 (-298)+
   sg_split_total s A B kact r c.

Lemma sdpa_units_finite : forall w u,floating_finite_units Binary32 w=Some u -> policy_finite w.
Proof.
 intros w u U;destruct (fp32_units_real w u U) as [F _];split;[|exact F].
 rewrite (floating_finite_units_ieee Binary32 eq_refl) in U;destruct (floating_raw_validb Binary32 w) eqn:V;[|discriminate].
 apply floating_raw_validb_spec;exact V.
Qed.

(** Every output of a guarded tile of a split-TF32 stage, under the device premise. *)
Theorem sdpa_guarded_stage : forall s t A B kact tile rho gam native value,
  sg_shape_validb s=true -> sg_tile_validb s t=true -> tc_words_valid A -> tc_words_valid B ->
  sg_words_split_ok A -> sg_words_split_ok B ->
  sg_guardb s t A B kact tile=true -> (rho<gt_bm t)%nat -> (gam<gt_bn t)%nat -> (kact<=sg_kact_limit)%nat ->
  a100_mma_tf32_numerical_conformance native ->
  sg_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8)
    (seq 0 (sg_instructions kact)) 0 value ->
  let r:=(gt_row_base s t tile+rho)%nat in let c:=(gt_col_base s t tile+gam)%nat in
  sdpa_split_stage value (sg_x s A r) (sg_y s B r c) kact.
Proof.
 intros s t A B kact tile rho gam native value ShapeValid TileValid AValid BValid ASplit BSplit Guard Rho Gam Limit Conforming Chain r c.
 destruct (sg_guarded_policy s t A B kact tile rho gam native value ShapeValid TileValid AValid BValid ASplit BSplit Guard Rho Gam
   Limit Conforming Chain) as [un [Un Bound]].
 exists s,A,B,r,c;split;[|split;[intros;split;reflexivity|split;[exact (sdpa_units_finite _ _ Un)|exact Bound]]].
 exact (conj (sg_split_arith_of s ShapeValid) (conj AValid (conj BValid
   (conj (sg_source_small s t A B kact tile rho gam ShapeValid TileValid AValid BValid Guard Rho Gam Limit) Limit)))).
Qed.

Definition sdpa_gamma (n:nat) := (1+/8388608)^n-1.
Definition sdpa_norm_factor := (1+sg_delta)^2*(1+2*sg_delta).
Definition sdpa_split_factor := sg_delta^2*(3+2*sg_delta).
(** The relative factor of a stage of [kact] K positions. *)
Definition sdpa_stage_factor (kact:nat) := sdpa_gamma (sg_instructions kact*10)*sdpa_norm_factor+sdpa_split_factor.

Lemma sdpa_tau_value : sg_tau=/174224571863520493293247799005065324265472.
Proof. reflexivity. Qed.
Lemma sdpa_kept_norm_bound : forall X Y,0<=X<=2 -> 0<=Y<=2 ->
 sdpa_kept_norm X Y<=sdpa_norm_factor*(X*Y)+32*sg_tau.
Proof.
 intros X Y HX HY;destruct sg_constants_positive as [_ T0].
 assert (T1:sg_tau<=/1000000) by (rewrite sdpa_tau_value;lra).
 unfold sdpa_kept_norm,sdpa_hi_bound,sdpa_lo_bound,sg_residual,sdpa_norm_factor,sg_delta.
 assert (0<=sg_tau*X<=2*sg_tau) by nra;assert (0<=sg_tau*Y<=2*sg_tau) by nra.
 assert (0<=sg_tau*sg_tau<=sg_tau) by nra.
 nra.
Qed.
Lemma sdpa_split_error_bound : forall X Y,0<=X<=2 -> 0<=Y<=2 ->
 sg_split_error X Y<=sdpa_split_factor*(X*Y)+8*sg_tau.
Proof.
 intros X Y HX HY;destruct sg_constants_positive as [_ T0].
 assert (T1:sg_tau<=/1000000) by (rewrite sdpa_tau_value;lra).
 unfold sg_split_error,sg_residual,sdpa_split_factor,sg_delta.
 assert (0<=sg_tau*X<=2*sg_tau) by nra;assert (0<=sg_tau*Y<=2*sg_tau) by nra.
 assert (0<=sg_tau*sg_tau<=sg_tau) by nra.
 nra.
Qed.

Lemma sdpa_inr_3840 : INR 3840=3840.
Proof. rewrite INR_IZR_INZ;reflexivity. Qed.
Lemma sdpa_inr_1920 : INR 1920=1920.
Proof. rewrite INR_IZR_INZ;reflexivity. Qed.
Lemma sdpa_inr_1024 : INR 1024=1024.
Proof. rewrite INR_IZR_INZ;reflexivity. Qed.
Lemma sdpa_inr_512 : INR 512=512.
Proof. rewrite INR_IZR_INZ;reflexivity. Qed.
Lemma sdpa_gamma_nonneg : forall n,0<=sdpa_gamma n.
Proof. intros n;unfold sdpa_gamma;pose proof (policy_pow_ge_one (/8388608) n ltac:(lra));lra. Qed.
Lemma sdpa_gamma_3840 : sdpa_gamma 3840<=3840/8384768.
Proof.
 unfold sdpa_gamma;pose proof (policy_gamma_bound (/8388608) 3840 ltac:(lra) ltac:(rewrite sdpa_inr_3840;lra)) as G.
 rewrite sdpa_inr_3840 in G;replace (3840*/8388608/(1-3840*/8388608)) with (3840/8384768) in G by field;exact G.
Qed.
Lemma sdpa_gamma_1920 : sdpa_gamma 1920<=1920/8386688.
Proof.
 unfold sdpa_gamma;pose proof (policy_gamma_bound (/8388608) 1920 ltac:(lra) ltac:(rewrite sdpa_inr_1920;lra)) as G.
 rewrite sdpa_inr_1920 in G;replace (1920*/8388608/(1-1920*/8388608)) with (1920/8386688) in G by field;exact G.
Qed.
Lemma sdpa_instructions_bound : forall kact,(kact<=1024)%nat -> (sg_instructions kact*10<=3840)%nat.
Proof.
 intros kact K;unfold sg_instructions,sg_steps.
 assert ((kact+7)/8<=1031/8)%nat by (apply Nat.Div0.div_le_mono;lia).
 change (1031/8)%nat with 128%nat in H;lia.
Qed.

Theorem sdpa_stage_closed : forall value x y kact,sdpa_split_stage value x y kact -> (kact<=1024)%nat ->
 (forall k,(k<kact)%nat -> Rabs (x k)<=2 /\ Rabs (y k)<=2) ->
 policy_finite value /\
 Rabs (fp32_word_real value-policy_sum kact (fun k=>x k*y k))<=
  sdpa_stage_factor kact*policy_sum kact (fun k=>Rabs (x k)*Rabs (y k))+bpow radix2 (-100).
Proof.
 intros value x y kact [s [A [B [r [c [Premises [Same [Finite Bound]]]]]]]] Kact Small.
 split;[exact Finite|].
 assert (Exact:sg_exact s A B kact r c=policy_sum kact (fun k=>x k*y k)).
 { unfold sg_exact;apply policy_sum_ext;intros k K;destruct (Same k K) as [-> ->];reflexivity. }
 rewrite Exact in Bound.
 set (N:=(sg_instructions kact*10)%nat) in *.
 set (T:=sg_norm s A B kact r c) in *.
 assert (T0:(0<=T)%Z).
 { apply le_IZR;unfold T,sg_norm;rewrite sg_izr_zsum;apply policy_sum_nonneg;intros;apply IZR_le,Z.abs_nonneg. }
 pose proof (sdpa_budget_real N 8388608 (2^172) T ltac:(lia) ltac:(lia) T0) as Budget.
 fold (tc_a100_budget N T) in Budget.
 change ((1+/8388608)^N-1) with (sdpa_gamma N) in Budget.
 pose proof (sdpa_gamma_nonneg N) as G0.
 assert (GN:sdpa_gamma N<=sdpa_gamma 3840).
 { unfold sdpa_gamma;pose proof (policy_pow_monotone (/8388608) N 3840 ltac:(lra) (sdpa_instructions_bound kact Kact)) as M.
   set (p1:=(1+/8388608)^N) in *;set (p2:=(1+/8388608)^3840) in *;lra. }
 pose proof sdpa_gamma_3840 as G3840.
 set (XY:=policy_sum kact (fun k=>Rabs (x k)*Rabs (y k))).
 assert (XY0:0<=XY) by (apply policy_sum_nonneg;intros;apply Rmult_le_pos;apply Rabs_pos).
 destruct sg_constants_positive as [_ Tau0].
 assert (Kr:INR kact<=1024) by (rewrite <-sdpa_inr_1024;apply le_INR;exact Kact).
 (* the norm *)
 assert (Norm:IZR T*bpow radix2 (-298)<=sdpa_norm_factor*XY+INR kact*(32*sg_tau)).
 { eapply Rle_trans;[apply sdpa_norm_real;exact Premises|].
   unfold XY;rewrite <-policy_sum_scale,<-policy_sum_const,<-policy_sum_plus.
   apply policy_sum_le;intros k K;destruct (Same k K) as [-> ->];destruct (Small k K) as [Sx Sy].
   apply sdpa_kept_norm_bound;split;try apply Rabs_pos;assumption. }
 (* the split error *)
 assert (Split:sg_split_total s A B kact r c<=sdpa_split_factor*XY+INR kact*(8*sg_tau)).
 { unfold sg_split_total,XY;rewrite <-policy_sum_scale,<-policy_sum_const,<-policy_sum_plus.
   apply policy_sum_le;intros k K;destruct (Same k K) as [-> ->];destruct (Small k K) as [Sx Sy].
   apply sdpa_split_error_bound;split;try apply Rabs_pos;assumption. }
 (* the budget in real numbers *)
 assert (P298:0<bpow radix2 (-298)) by apply bpow_gt_0.
 assert (Scaled:IZR (tc_a100_budget N T)*bpow radix2 (-298)<=
   sdpa_gamma N*(IZR T*bpow radix2 (-298)+8388608*(1+IZR (2^172))*bpow radix2 (-298))).
 { apply Rle_trans with (sdpa_gamma N*(IZR T+8388608*(1+IZR (2^172)))*bpow radix2 (-298)).
   - apply Rmult_le_compat_r;[lra|exact Budget].
   - lra. }
 assert (Noise:8388608*(1+IZR (2^172))*bpow radix2 (-298)<=bpow radix2 (-102)).
 { change (IZR (2^172)) with (bpow radix2 172).
   replace (8388608*(1+bpow radix2 172)*bpow radix2 (-298)) with (bpow radix2 (-275)+bpow radix2 (-103)).
   2:{ change 8388608 with (bpow radix2 23);rewrite Rmult_plus_distr_l,Rmult_plus_distr_r,Rmult_1_r,<-!bpow_plus;reflexivity. }
   change (bpow radix2 (-275)) with (/60708402882054033466233184588234965832575213720379360039119137804340758912662765568).
   change (bpow radix2 (-103)) with (/10141204801825835211973625643008).
   change (bpow radix2 (-102)) with (/5070602400912917605986812821504).
   lra. }
 assert (GammaSmall:sdpa_gamma N<=1) by lra.
 assert (Tail:sdpa_gamma N*(INR kact*(32*sg_tau)+bpow radix2 (-102))+INR kact*(8*sg_tau)<=bpow radix2 (-100)).
 { rewrite sdpa_tau_value.
   change (bpow radix2 (-102)) with (/5070602400912917605986812821504).
   change (bpow radix2 (-100)) with (/1267650600228229401496703205376).
   assert (0<=INR kact) by apply pos_INR.
   assert (sdpa_gamma N*(INR kact*(32*/174224571863520493293247799005065324265472)+/5070602400912917605986812821504)<=
     1*(1024*(32*/174224571863520493293247799005065324265472)+/5070602400912917605986812821504)).
   { apply Rmult_le_compat;[lra|nra|lra|nra]. }
   nra. }
 unfold sdpa_stage_factor;fold N.
 assert (sdpa_gamma N*(IZR T*bpow radix2 (-298))<=sdpa_gamma N*(sdpa_norm_factor*XY+INR kact*(32*sg_tau)))
  by (apply Rmult_le_compat_l;lra).
 assert (sdpa_gamma N*(8388608*(1+IZR (2^172))*bpow radix2 (-298))<=sdpa_gamma N*bpow radix2 (-102))
  by (apply Rmult_le_compat_l;lra).
 nra.
Qed.

(** The two stages of the pipeline. *)
Definition sdpa_qk_factor : R := 4596/10000000.
Definition sdpa_pv_factor : R := 2302/10000000.
Lemma sdpa_qk_factor_bound : sdpa_stage_factor 1024<=sdpa_qk_factor.
Proof.
 unfold sdpa_stage_factor;replace (sg_instructions 1024*10)%nat with 3840%nat by reflexivity.
 pose proof sdpa_gamma_3840;pose proof (sdpa_gamma_nonneg 3840).
 unfold sdpa_norm_factor,sdpa_split_factor,sg_delta,sdpa_qk_factor.
 assert (sdpa_gamma 3840*((1+/2048)^2*(1+2*/2048))<=3840/8384768*((1+/2048)^2*(1+2*/2048)))
  by (apply Rmult_le_compat_r;[nra|lra]).
 lra.
Qed.
Lemma sdpa_pv_factor_bound : sdpa_stage_factor 512<=sdpa_pv_factor.
Proof.
 unfold sdpa_stage_factor;replace (sg_instructions 512*10)%nat with 1920%nat by reflexivity.
 pose proof sdpa_gamma_1920;pose proof (sdpa_gamma_nonneg 1920).
 unfold sdpa_norm_factor,sdpa_split_factor,sg_delta,sdpa_pv_factor.
 assert (sdpa_gamma 1920*((1+/2048)^2*(1+2*/2048))<=1920/8386688*((1+/2048)^2*(1+2*/2048)))
  by (apply Rmult_le_compat_r;[nra|lra]).
 lra.
Qed.

(** ** Softmax under a bounded logit perturbation *)
Definition sdpa_softmax_real n (z:nat->R) i := exp (z i)/policy_sum n (fun j=>exp (z j)).

Lemma sdpa_exp_sum_positive : forall n (z:nat->R),(0<n)%nat -> 0<policy_sum n (fun j=>exp (z j)).
Proof.
 intros n z N;destruct n as [|n];[lia|].
 rewrite policy_sum_shift;pose proof (exp_pos (z 0%nat)).
 assert (0<=policy_sum n (fun j=>exp (z (S j)))) by (apply policy_sum_nonneg;intros;left;apply exp_pos).
 lra.
Qed.
Lemma sdpa_softmax_sum : forall n z,(0<n)%nat -> policy_sum n (fun j=>sdpa_softmax_real n z j)=1.
Proof.
 intros n z N;pose proof (sdpa_exp_sum_positive n z N) as P.
 unfold sdpa_softmax_real,Rdiv.
 rewrite (policy_sum_ext _ _ (fun j=>/policy_sum n (fun j=>exp (z j))*exp (z j))) by (intros;ring).
 rewrite policy_sum_scale;field;lra.
Qed.
Lemma sdpa_softmax_range : forall n z i,(i<n)%nat -> 0<=sdpa_softmax_real n z i<=1.
Proof.
 intros n z i I;pose proof (sdpa_exp_sum_positive n z ltac:(lia)) as P.
 pose proof (policy_sum_term n (fun j=>exp (z j)) i I ltac:(intros;left;apply exp_pos)) as Term.
 unfold sdpa_softmax_real;split.
 - unfold Rdiv;apply Rmult_le_pos;[left;apply exp_pos|left;apply Rinv_0_lt_compat;lra].
 - apply Rmult_le_reg_r with (policy_sum n (fun j=>exp (z j)));[lra|].
   unfold Rdiv;rewrite Rmult_assoc,Rinv_l by lra;cbv beta in Term;lra.
Qed.

Lemma sdpa_sum_minus : forall n f g,policy_sum n (fun i=>f i-g i)=policy_sum n f-policy_sum n g.
Proof. induction n as [|n IH];intros f g;cbn;[ring|rewrite IH;ring]. Qed.

(** The chord of the positive part: for [a <= w, W <= b], [(w - W)^+ (b - a) <= (b - W)(w - a)]. *)
Lemma sdpa_positive_chord : forall a b w W,a<=w<=b -> a<=W<=b -> Rmax 0 (w-W)*(b-a)<=(b-W)*(w-a).
Proof.
 intros a b w W Hw HW;unfold Rmax;destruct (Rle_dec 0 (w-W));nra.
Qed.

(** Softmax is Lipschitz under logit perturbations in the max-norm: the factor is
    [(e^delta - 1)/(e^delta + 1) = tanh(delta/2)] times the range of the weights. *)
Theorem sdpa_softmax_perturbation : forall n (z x v:nat->R) delta vmin vmax,
 (0<n)%nat -> 0<delta ->
 (forall j,(j<n)%nat -> Rabs (x j-z j)<=delta) ->
 (forall j,(j<n)%nat -> vmin<=v j<=vmax) ->
 Rabs (policy_sum n (fun j=>sdpa_softmax_real n x j*v j)-policy_sum n (fun j=>sdpa_softmax_real n z j*v j))<=
  (exp delta-1)/(exp delta+1)*(vmax-vmin).
Proof.
 intros n z x v delta vmin vmax N D Close Range.
 set (p:=sdpa_softmax_real n z);set (ph:=sdpa_softmax_real n x).
 pose proof (sdpa_softmax_sum n z N) as Sp;pose proof (sdpa_softmax_sum n x N) as Sph;fold p in Sp;fold ph in Sph.
 set (Tp:=policy_sum n (fun j=>Rmax 0 (ph j-p j))).
 assert (Shift:forall c,policy_sum n (fun j=>ph j*v j)-policy_sum n (fun j=>p j*v j)=
   policy_sum n (fun j=>(ph j-p j)*(v j-c))).
 { intros c.
   assert (Zero:policy_sum n (fun j=>ph j-p j)=0).
   { assert (Sp':policy_sum n p=1) by exact Sp;assert (Sph':policy_sum n ph=1) by exact Sph.
     rewrite sdpa_sum_minus;first [rewrite Sph',Sp'|rewrite Sph,Sp];ring. }
   symmetry;rewrite (policy_sum_ext _ _ (fun j=>(ph j*v j-p j*v j)-c*(ph j-p j))) by (intros;ring).
   rewrite sdpa_sum_minus,policy_sum_scale,Zero,sdpa_sum_minus;ring. }
 assert (VR:0<=vmax-vmin).
 { destruct n as [|n];[lia|];destruct (Range 0%nat ltac:(lia));lra. }
 assert (Upper:policy_sum n (fun j=>ph j*v j)-policy_sum n (fun j=>p j*v j)<=Tp*(vmax-vmin)).
 { rewrite (Shift vmin);apply Rle_trans with (policy_sum n (fun j=>(vmax-vmin)*Rmax 0 (ph j-p j))).
   - apply policy_sum_le;intros j J;destruct (Range j J);unfold Rmax;destruct (Rle_dec 0 (ph j-p j));nra.
   - rewrite policy_sum_scale;unfold Tp;right;ring. }
 assert (Lower:-(Tp*(vmax-vmin))<=policy_sum n (fun j=>ph j*v j)-policy_sum n (fun j=>p j*v j)).
 { rewrite (Shift vmax);apply Rle_trans with (policy_sum n (fun j=>(-(vmax-vmin))*Rmax 0 (ph j-p j))).
   - rewrite policy_sum_scale;unfold Tp;right;ring.
   - apply policy_sum_le;intros j J;destruct (Range j J);unfold Rmax;destruct (Rle_dec 0 (ph j-p j));nra. }
 (* the positive part *)
 set (E:=exp delta).
 assert (E1:1<E) by (unfold E;rewrite <-exp_0;apply exp_increasing;lra).
 set (a:=/E).
 assert (Ea:E*a=1) by (unfold a;field;lra).
 assert (A0:0<a) by (unfold a;apply Rinv_0_lt_compat;lra).
 assert (A1:a<1) by (unfold a;rewrite <-Rinv_1;apply Rinv_lt_contravar;lra).
 set (Zs:=policy_sum n (fun j=>exp (z j))).
 set (Xs:=policy_sum n (fun j=>exp (x j))).
 assert (Z0:0<Zs) by (apply sdpa_exp_sum_positive;exact N).
 assert (X0:0<Xs) by (apply sdpa_exp_sum_positive;exact N).
 set (w:=fun j=>exp (x j-z j)).
 set (W:=Xs/Zs).
 assert (W0:0<W) by (unfold W,Rdiv;apply Rmult_lt_0_compat;[lra|apply Rinv_0_lt_compat;lra]).
 assert (Wrange:forall j,(j<n)%nat -> a<=w j<=E).
 { intros j J;pose proof (Close j J) as C;apply Rabs_le_inv in C;unfold w,a,E;rewrite <-exp_Ropp;split;
   apply policy_exp_monotone;lra. }
 assert (Pw:forall j,p j*w j=exp (x j)/Zs).
 { intros j;unfold p,w,sdpa_softmax_real;fold Zs;unfold Rminus;rewrite exp_plus,exp_Ropp;field;split;[lra|apply Rgt_not_eq,exp_pos]. }
 assert (Ph:forall j,ph j=p j*w j/W).
 { intros j;rewrite Pw;unfold ph,sdpa_softmax_real,W;fold Xs;field;lra. }
 assert (Wsum:policy_sum n (fun j=>p j*w j)=W).
 { rewrite (policy_sum_ext _ _ (fun j=>/Zs*exp (x j))) by (intros j _;rewrite Pw;unfold Rdiv;ring).
   rewrite policy_sum_scale;fold Xs;unfold W,Rdiv;ring. }
 assert (Pnn:forall j,(j<n)%nat -> 0<=p j) by (intros j J;exact (proj1 (sdpa_softmax_range n z j J))).
 assert (WR:a<=W<=E).
 { split.
   - rewrite <-Wsum;replace a with (a*1) by ring;rewrite <-Sp,<-policy_sum_scale;apply policy_sum_le;intros j J.
     destruct (Wrange j J);pose proof (Pnn j J);nra.
   - rewrite <-Wsum;replace E with (E*1) by ring;rewrite <-Sp,<-policy_sum_scale;apply policy_sum_le;intros j J.
     destruct (Wrange j J);pose proof (Pnn j J);nra. }
 set (cW:=(E-W)/((E-a)*W)).
 assert (C0:0<=cW).
 { unfold cW,Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;apply Rmult_lt_0_compat;lra]. }
 assert (Positive:Tp<=cW*(W-a)).
 { apply Rle_trans with (policy_sum n (fun j=>cW*(p j*w j-a*p j))).
   - unfold Tp;apply policy_sum_le;intros j J.
     destruct (Wrange j J) as [Wa WE];pose proof (Pnn j J) as PJ.
     assert (Diff:ph j-p j=p j/W*(w j-W)) by (rewrite Ph;field;lra).
     rewrite Diff.
     assert (PW:0<=p j/W) by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
     assert (Chord:Rmax 0 (w j-W)*(E-a)<=(E-W)*(w j-a)) by (apply sdpa_positive_chord;lra).
     assert (Max:Rmax 0 (p j/W*(w j-W))=p j/W*Rmax 0 (w j-W)).
     { unfold Rmax;destruct (Rle_dec 0 (p j/W*(w j-W)));destruct (Rle_dec 0 (w j-W));
        [reflexivity| |nra|ring];destruct PW as [PW|PW];[nra|rewrite <-PW;ring]. }
     rewrite Max.
     assert (MaxBound:Rmax 0 (w j-W)<=(E-W)*(w j-a)/(E-a)).
     { apply Rmult_le_reg_r with (E-a);[lra|];unfold Rdiv;rewrite Rmult_assoc,Rinv_l by lra;lra. }
     apply Rle_trans with (p j/W*((E-W)*(w j-a)/(E-a)));[apply Rmult_le_compat_l;lra|].
     unfold cW;right;field;lra.
   - assert (Sp':policy_sum n p=1) by exact Sp.
     rewrite policy_sum_scale,sdpa_sum_minus,Wsum,policy_sum_scale;rewrite ?Sp,?Sp';right;ring. }
 assert (Factor:cW*(W-a)<=(E-1)/(E+1)).
 { assert (Eq:(E-1)/(E+1)-cW*(W-a)=E*(W-1)^2/((E*E-1)*W)).
   { unfold cW,a;field;repeat split;try lra;nra. }
   assert (0<=E*(W-1)^2/((E*E-1)*W)).
   { unfold Rdiv;apply Rmult_le_pos;[apply Rmult_le_pos;[lra|apply pow2_ge_0]|].
     left;apply Rinv_0_lt_compat,Rmult_lt_0_compat;nra. }
   lra. }
 apply Rabs_le;split;[|apply Rle_trans with (Tp*(vmax-vmin));[exact Upper|apply Rmult_le_compat_r;lra]].
 assert (Tp*(vmax-vmin)<=(E-1)/(E+1)*(vmax-vmin)) by (apply Rmult_le_compat_r;lra).
 lra.
Qed.

(** [tanh(delta/2) <= delta/(2 - delta)] for [0 <= delta < 1]. *)
Definition sdpa_shift (delta:R) := delta/(2-delta).
Lemma sdpa_shift_bound : forall delta,0<=delta<1 -> (exp delta-1)/(exp delta+1)<=sdpa_shift delta.
Proof.
 intros delta D;unfold sdpa_shift.
 pose proof (policy_exp_small_upper delta D) as U.
 set (E:=exp delta) in *.
 assert (E1:1<=E) by (unfold E;rewrite <-exp_0;apply policy_exp_monotone;lra).
 assert (EU:E*(1-delta)<=1).
 { apply Rmult_le_reg_r with (/(1-delta));[apply Rinv_0_lt_compat;lra|].
   rewrite Rmult_assoc,Rinv_r,Rmult_1_r,Rmult_1_l by lra;exact U. }
 assert (Eq:delta/(2-delta)-(E-1)/(E+1)=2*(1-E*(1-delta))/((E+1)*(2-delta))) by (field;lra).
 assert (0<=2*(1-E*(1-delta))/((E+1)*(2-delta))).
 { unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat,Rmult_lt_0_compat;lra]. }
 lra.
Qed.

(** ** The pipeline row *)
Definition sdpa_scale_word : Z := 1023410176.
Lemma sdpa_scale_value : fp32_word_real sdpa_scale_word=/32.
Proof. unfold sdpa_scale_word;fp32_constant_value 8388608 268435456. Qed.
Lemma sdpa_scale_finite : policy_finite sdpa_scale_word.
Proof. split;[unfold floating_raw_valid,sdpa_scale_word;cbn;lia|apply expa_constant_finite;unfold sdpa_scale_word;lia]. Qed.

(** The exact real attention of one output: [q] is the row of Q, [kw j] the row [j] of K and [v] the
    column of V. *)
Definition sdpa_score (q:nat->Z) (kw:nat->nat->Z) j := policy_sum 1024 (fun k=>fp32_word_real (q k)*fp32_word_real (kw j k)).
Definition sdpa_logit q kw j := sdpa_score q kw j/32.
Definition sdpa_exact q kw (v:nat->Z) := policy_sum 512 (fun j=>sdpa_softmax_real 512 (sdpa_logit q kw) j*fp32_word_real (v j)).
(** The pipeline words: [s j] is the qk output [S^_j], then the scale and Softmax stages. *)
Definition sdpa_scaled (s:nat->Z) j := policy_multiply (s j) sdpa_scale_word.
Definition sdpa_probability s j := softmax_output 16 16 2 1 (sdpa_scaled s) j.

(** The Softmax constants of [sdpa_softmax_bound]. *)
Definition sdpa_rho : R := 395/10000000.
Definition sdpa_alpha : R := 22/1000000000.
(** The logit perturbation of a row whose exact scores are at most [smax]. *)
Definition sdpa_logit_delta smax :=
 ((sdpa_qk_factor+fp32_u*(1+sdpa_qk_factor))*smax+(1+fp32_u)*bpow radix2 (-100))/32+policy_tiny.
(** The whole-chain bound. *)
Definition sdpa_chain_bound smax range o :=
 let f:=sdpa_shift (sdpa_logit_delta smax)*range in
 f+sdpa_rho*(o+f)+512*sdpa_alpha+sdpa_pv_factor*((1+sdpa_rho)*(o+f)+512*sdpa_alpha)+bpow radix2 (-100).

Lemma sdpa_width : softmax_width 16 16 2 1=512%nat.
Proof. reflexivity. Qed.

Lemma sdpa_logit_delta_range : forall smax,0<=smax<=1024 -> 0<sdpa_logit_delta smax<1/50.
Proof.
 intros smax S;unfold sdpa_logit_delta,sdpa_qk_factor.
 rewrite fp32_u_value,policy_tiny_value;change (bpow radix2 (-100)) with (/1267650600228229401496703205376).
 split;lra.
Qed.

(** One output of the pipeline, for every input word of Q, K and V in [[0, 1]]. *)
Theorem sdpa_chain_error : forall q kw v s out smax vmin vmax,
 (forall k,(k<1024)%nat -> 0<=fp32_word_real (q k)<=1) ->
 (forall j k,(j<512)%nat -> (k<1024)%nat -> 0<=fp32_word_real (kw j k)<=1) ->
 (forall j,(j<512)%nat -> vmin<=fp32_word_real (v j)<=vmax) -> 0<=vmin -> vmax<=1 ->
 (forall j,(j<512)%nat -> sdpa_score q kw j<=smax) -> smax<=1024 ->
 (forall j,(j<512)%nat -> sdpa_split_stage (s j) (fun k=>fp32_word_real (q k)) (fun k=>fp32_word_real (kw j k)) 1024) ->
 sdpa_split_stage out (fun j=>fp32_word_real (sdpa_probability s j)) (fun j=>fp32_word_real (v j)) 512 ->
 Rabs (fp32_word_real out-sdpa_exact q kw v)<=sdpa_chain_bound smax (vmax-vmin) (sdpa_exact q kw v).
Proof.
 intros q kw v s out smax vmin vmax Q KW V Vmin Vmax Smax S1024 QK PV.
 pose proof policy_u_range as U;pose proof (proj1 (proj2 policy_constants_positive)) as Tiny.
 pose proof sdpa_qk_factor_bound as FQ;pose proof sdpa_pv_factor_bound as FP.
 assert (Score0:forall j,(j<512)%nat -> 0<=sdpa_score q kw j).
 { intros j J;apply policy_sum_nonneg;intros k K;destruct (Q k K);destruct (KW j k J K);nra. }
 assert (Smax0:0<=smax) by (pose proof (Score0 0%nat ltac:(lia));pose proof (Smax 0%nat ltac:(lia));lra).
 set (delta:=sdpa_logit_delta smax).
 destruct (sdpa_logit_delta_range smax ltac:(lra)) as [D0 D1];fold delta in D0,D1.
 (* qk and scale *)
 assert (Logit:forall j,(j<512)%nat -> policy_finite (sdpa_scaled s j) /\
   Rabs (fp32_word_real (sdpa_scaled s j)-sdpa_logit q kw j)<=delta).
 { intros j J.
   destruct (sdpa_stage_closed _ _ _ _ (QK j J) ltac:(lia)) as [Fin Err].
   { intros k K;destruct (Q k K);destruct (KW j k J K);rewrite !Rabs_pos_eq by lra;lra. }
   assert (AbsScore:policy_sum 1024 (fun k=>Rabs (fp32_word_real (q k))*Rabs (fp32_word_real (kw j k)))=sdpa_score q kw j).
   { apply policy_sum_ext;intros k K;destruct (Q k K);destruct (KW j k J K);rewrite !Rabs_pos_eq by lra;reflexivity. }
   cbv beta in Err;rewrite AbsScore in Err;fold (sdpa_score q kw j) in Err.
   pose proof (Score0 j J) as P0;pose proof (Smax j J) as PS.
   set (S:=sdpa_score q kw j) in *;set (Sh:=fp32_word_real (s j)) in *.
   assert (E1:Rabs (Sh-S)<=sdpa_qk_factor*smax+bpow radix2 (-100)).
   { assert (sdpa_stage_factor 1024*S<=sdpa_qk_factor*smax).
     { apply Rmult_le_compat;[unfold sdpa_stage_factor;pose proof (sdpa_gamma_nonneg (sg_instructions 1024*10));
         unfold sdpa_norm_factor,sdpa_split_factor,sg_delta;nra|lra|lra|lra]. }
     lra. }
   assert (ShB:Rabs Sh<=(1+sdpa_qk_factor)*smax+bpow radix2 (-100)).
   { replace Sh with (S+(Sh-S)) by ring;eapply Rle_trans;[apply Rabs_triang|].
     rewrite (Rabs_pos_eq S) by lra;lra. }
   assert (Over:Rabs (Sh*fp32_word_real sdpa_scale_word)<=policy_overflow).
   { rewrite sdpa_scale_value,Rabs_mult,(Rabs_pos_eq (/32)) by lra.
     unfold policy_overflow,sdpa_qk_factor in *;change (bpow radix2 (-100)) with (/1267650600228229401496703205376) in *;
     nra. }
   destruct (policy_multiply_error (s j) sdpa_scale_word Fin sdpa_scale_finite Over) as [F [_ M]].
   split;[exact F|].
   fold (sdpa_scaled s j) in M;rewrite sdpa_scale_value in M;fold Sh in M.
   unfold sdpa_logit;fold S.
   replace (fp32_word_real (sdpa_scaled s j)-S/32) with
     ((fp32_word_real (sdpa_scaled s j)-Sh*/32)+(Sh-S)/32) by (field;lra).
   eapply Rle_trans;[apply Rabs_triang|].
   rewrite Rabs_mult,(Rabs_pos_eq (/32)) in M by lra.
   unfold Rdiv;rewrite Rabs_mult,(Rabs_pos_eq (/32)) by lra.
   unfold delta,sdpa_logit_delta.
   assert (fp32_u*(Rabs Sh*/32)<=fp32_u*(((1+sdpa_qk_factor)*smax+bpow radix2 (-100))*/32))
     by (apply Rmult_le_compat_l;lra).
   assert (Rabs (Sh-S)*/32<=(sdpa_qk_factor*smax+bpow radix2 (-100))*/32) by (apply Rmult_le_compat_r;lra).
   unfold Rdiv;lra. }
 (* Softmax *)
 assert (Row:softmax_row_finite (softmax_width 16 16 2 1) (sdpa_scaled s)).
 { intros i I;rewrite sdpa_width in I;exact (proj1 (Logit i I)). }
 set (x:=fun j=>fp32_word_real (sdpa_scaled s j)).
 set (ph:=sdpa_softmax_real 512 x).
 set (P:=fun j=>fp32_word_real (sdpa_probability s j)).
 assert (Soft:forall j,(j<512)%nat -> Rabs (P j-ph j)<=sdpa_rho*ph j+sdpa_alpha).
 { intros j J.
   destruct (sdpa_softmax_bound (sdpa_scaled s) j Row ltac:(rewrite sdpa_width;exact J)) as [_ B].
   unfold softmax_exact in B;rewrite sdpa_width in B;exact B. }
 assert (PhR:forall j,(j<512)%nat -> 0<=ph j<=1) by (intros;apply sdpa_softmax_range;assumption).
 (* the logit perturbation *)
 set (o:=sdpa_exact q kw v).
 set (vv:=fun j=>fp32_word_real (v j)).
 set (f:=sdpa_shift delta*(vmax-vmin)).
 assert (VR:0<=vmax-vmin) by (destruct (V 0%nat ltac:(lia));lra).
 assert (Pert:Rabs (policy_sum 512 (fun j=>ph j*vv j)-o)<=f).
 { unfold o,sdpa_exact,f,ph;fold vv.
   eapply Rle_trans;[apply (sdpa_softmax_perturbation 512 (sdpa_logit q kw) x vv delta vmin vmax);
     [lia|lra|intros j J;exact (proj2 (Logit j J))|intros j J;exact (V j J)]|].
   apply Rmult_le_compat_r;[lra|apply sdpa_shift_bound;lra]. }
 assert (F0:0<=f).
 { unfold f,sdpa_shift;apply Rmult_le_pos;[unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]|lra]. }
 assert (O0:0<=o).
 { unfold o,sdpa_exact;apply policy_sum_nonneg;intros j J;
   destruct (sdpa_softmax_range 512 (sdpa_logit q kw) j J);destruct (V j J);nra. }
 assert (PhV:policy_sum 512 (fun j=>ph j*vv j)<=o+f) by (apply Rabs_le_inv in Pert;lra).
 assert (Vsum:policy_sum 512 vv<=512).
 { apply Rle_trans with (INR 512*1);[apply policy_sum_bounded;intros j J;destruct (V j J);unfold vv;lra|
   rewrite sdpa_inr_512;lra]. }
 assert (VV:forall j,(j<512)%nat -> 0<=vv j<=1) by (intros j J;destruct (V j J);unfold vv;lra).
 (* pv *)
 destruct (sdpa_stage_closed _ _ _ _ PV ltac:(lia)) as [_ Out].
 { intros j J;change (Rabs (P j)<=2 /\ Rabs (vv j)<=2);destruct (VV j J);pose proof (Soft j J) as SJ;pose proof (PhR j J);
   rewrite (Rabs_pos_eq (vv j)) by lra;split;[|lra].
   replace (P j) with (ph j+(P j-ph j)) by ring;eapply Rle_trans;[apply Rabs_triang|].
   rewrite (Rabs_pos_eq (ph j)) by lra;unfold sdpa_rho,sdpa_alpha in *;lra. }
 change (Rabs (fp32_word_real out-policy_sum 512 (fun j=>P j*vv j))<=
   sdpa_stage_factor 512*policy_sum 512 (fun j=>Rabs (P j)*Rabs (vv j))+bpow radix2 (-100)) in Out.
 assert (Abs:policy_sum 512 (fun j=>Rabs (P j)*Rabs (vv j))<=(1+sdpa_rho)*(o+f)+512*sdpa_alpha).
 { apply Rle_trans with (policy_sum 512 (fun j=>(1+sdpa_rho)*(ph j*vv j)+sdpa_alpha*vv j)).
   - apply policy_sum_le;intros j J;destruct (VV j J);pose proof (Soft j J) as SJ;pose proof (PhR j J).
     rewrite (Rabs_pos_eq (vv j)) by lra.
     assert (Rabs (P j)<=(1+sdpa_rho)*ph j+sdpa_alpha).
     { replace (P j) with (ph j+(P j-ph j)) by ring;eapply Rle_trans;[apply Rabs_triang|].
       rewrite (Rabs_pos_eq (ph j)) by lra;lra. }
     assert (Rabs (P j)*vv j<=((1+sdpa_rho)*ph j+sdpa_alpha)*vv j) by (apply Rmult_le_compat_r;lra).
     lra.
   - rewrite policy_sum_plus,!policy_sum_scale.
     assert (sdpa_alpha*policy_sum 512 vv<=sdpa_alpha*512) by (apply Rmult_le_compat_l;unfold sdpa_alpha;lra).
     assert ((1+sdpa_rho)*policy_sum 512 (fun j=>ph j*vv j)<=(1+sdpa_rho)*(o+f))
       by (apply Rmult_le_compat_l;unfold sdpa_rho;lra).
     lra. }
 assert (Prob:Rabs (policy_sum 512 (fun j=>P j*vv j)-policy_sum 512 (fun j=>ph j*vv j))<=sdpa_rho*(o+f)+512*sdpa_alpha).
 { rewrite <-sdpa_sum_minus.
   eapply Rle_trans;[apply (policy_sum_abs_le 512 _ (fun j=>sdpa_rho*(ph j*vv j)+sdpa_alpha*vv j))|].
   - intros j J;destruct (VV j J);pose proof (Soft j J) as SJ.
     replace (P j*vv j-ph j*vv j) with ((P j-ph j)*vv j) by ring.
     rewrite Rabs_mult,(Rabs_pos_eq (vv j)) by lra.
     assert (Rabs (P j-ph j)*vv j<=(sdpa_rho*ph j+sdpa_alpha)*vv j) by (apply Rmult_le_compat_r;lra).
     lra.
   - rewrite policy_sum_plus,!policy_sum_scale.
     assert (sdpa_alpha*policy_sum 512 vv<=sdpa_alpha*512) by (apply Rmult_le_compat_l;unfold sdpa_alpha;lra).
     assert (sdpa_rho*policy_sum 512 (fun j=>ph j*vv j)<=sdpa_rho*(o+f)) by (apply Rmult_le_compat_l;unfold sdpa_rho;lra).
     lra. }
 assert (Stage:sdpa_stage_factor 512*policy_sum 512 (fun j=>Rabs (P j)*Rabs (vv j))<=
   sdpa_pv_factor*((1+sdpa_rho)*(o+f)+512*sdpa_alpha)).
 { apply Rmult_le_compat;[unfold sdpa_stage_factor;pose proof (sdpa_gamma_nonneg (sg_instructions 512*10));
     unfold sdpa_norm_factor,sdpa_split_factor,sg_delta;nra|
     apply policy_sum_nonneg;intros;apply Rmult_le_pos;apply Rabs_pos|lra|exact Abs]. }
 unfold sdpa_chain_bound;fold delta f.
 replace (fp32_word_real out-o) with
   ((fp32_word_real out-policy_sum 512 (fun j=>P j*vv j))+
    (policy_sum 512 (fun j=>P j*vv j)-policy_sum 512 (fun j=>ph j*vv j))+
    (policy_sum 512 (fun j=>ph j*vv j)-o)) by ring.
 eapply Rle_trans;[apply Rabs_triang|].
 eapply Rle_trans;[apply Rplus_le_compat_r,Rabs_triang|].
 lra.
Qed.

(** ** The bound over the whole [torch.rand] domain *)
Theorem sdpa_chain_apriori : forall o,0<=o<=1 ->
 sdpa_chain_bound 1024 1 o<=7424/1000000+27/100000*o.
Proof.
 intros o O;unfold sdpa_chain_bound,sdpa_logit_delta,sdpa_shift,sdpa_qk_factor,sdpa_pv_factor,sdpa_rho,sdpa_alpha.
 rewrite fp32_u_value,policy_tiny_value;change (bpow radix2 (-100)) with (/1267650600228229401496703205376).
 set (d:=((4596/10000000+/16777216*(1+4596/10000000))*1024+(1+/16777216)*/1267650600228229401496703205376)/32+
   /1427247692705959881058285969449495136382746624).
 assert (D:0<d<=14710/1000000) by (unfold d;split;lra).
 assert (F:d/(2-d)<=7410/1000000).
 { apply Rmult_le_reg_r with (2-d);[lra|];unfold Rdiv;rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra;lra. }
 assert (F0:0<=d/(2-d)) by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
 rewrite Rmult_1_r.
 lra.
Qed.

(** Against the evaluator's criterion [atol + rtol |o|] with [atol = rtol = 1e-4]: at most [75] times. *)
Theorem sdpa_chain_criterion : forall q kw v s out,
 (forall k,(k<1024)%nat -> 0<=fp32_word_real (q k)<=1) ->
 (forall j k,(j<512)%nat -> (k<1024)%nat -> 0<=fp32_word_real (kw j k)<=1) ->
 (forall j,(j<512)%nat -> 0<=fp32_word_real (v j)<=1) ->
 (forall j,(j<512)%nat -> sdpa_split_stage (s j) (fun k=>fp32_word_real (q k)) (fun k=>fp32_word_real (kw j k)) 1024) ->
 sdpa_split_stage out (fun j=>fp32_word_real (sdpa_probability s j)) (fun j=>fp32_word_real (v j)) 512 ->
 Rabs (fp32_word_real out-sdpa_exact q kw v)<=7424/1000000+27/100000*sdpa_exact q kw v /\
 Rabs (fp32_word_real out-sdpa_exact q kw v)<=75*(/10000+/10000*Rabs (sdpa_exact q kw v)).
Proof.
 intros q kw v s out Q KW V QK PV.
 assert (Score:forall j,(j<512)%nat -> sdpa_score q kw j<=1024).
 { intros j J;apply Rle_trans with (INR 1024*1);[apply policy_sum_bounded;intros k K|rewrite sdpa_inr_1024;lra].
   destruct (Q k K);destruct (KW j k J K);nra. }
 pose proof (sdpa_chain_error q kw v s out 1024 0 1 Q KW V ltac:(lra) ltac:(lra) Score ltac:(lra) QK PV) as B.
 replace (1-0) with 1 in B by ring.
 set (o:=sdpa_exact q kw v) in *.
 assert (O:0<=o<=1).
 { unfold o,sdpa_exact;split.
   - apply policy_sum_nonneg;intros j J;destruct (sdpa_softmax_range 512 (sdpa_logit q kw) j J);destruct (V j J);nra.
   - rewrite <-(sdpa_softmax_sum 512 (sdpa_logit q kw) ltac:(lia));apply policy_sum_le;intros j J.
     destruct (sdpa_softmax_range 512 (sdpa_logit q kw) j J);destruct (V j J);nra. }
 pose proof (sdpa_chain_apriori o O).
 rewrite (Rabs_pos_eq o) by lra.
 split;lra.
Qed.

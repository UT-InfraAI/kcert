(** * Wide-count FP32 FMA chain reassociation up to 65,536 terms.
    Extends [ReassociatedFmaChains.reassociated_fma_chains_budget] from 2,304
    to 65,536 finite FP32 terms under a norm bound [term_units_norm <= 2^420],
    reusing [reassociated_fma_limit] (units of [2^-149]) under
    [fp32-reassociated-fma/v1]. *)
From Stdlib Require Import Lists.List Permutation ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingValue FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses.base Require Import RoundedReductionTree.
From Kcert.Analyses.numerics Require Import Tf32SourceChain ReassociatedFmaChains.
Import ListNotations.
Open Scope Z_scope.

Lemma wide_accumulation_bound : forall c N,
  0 <= N -> Z.of_nat c <= 131072 ->
  accumulation_error_budget c 16777216 (2^148) N <= Z.of_nat c * (N / 8388608 + 2^149).
Proof.
  induction c as [|c IH];intros N Hn Hc.
  - cbn;lia.
  - cbn [accumulation_error_budget];set (E:=accumulation_error_budget c 16777216 (2^148) N) in *.
    assert (HE:E <= Z.of_nat c * (N / 8388608 + 2^149)) by (apply IH;lia).
    assert (HE_le_N:E <= N + 2^167).
    { assert (Hdiv:N / 8388608 * 131072 <= N).
      { pose proof (Z.div_mod N 8388608 ltac:(lia));pose proof (Z.mod_pos_bound N 8388608 ltac:(lia));
        pose proof (Z.div_pos N 8388608 ltac:(lia) ltac:(lia));lia. }
      assert (Hc':Z.of_nat c * (N / 8388608) <= 131072 * (N / 8388608))
        by (apply Z.mul_le_mono_nonneg_r;[apply Z.div_pos;lia|lia]).
      assert (Hc2:Z.of_nat c * 2^149 <= 131072 * 2^149) by (apply Z.mul_le_mono_nonneg_r;[lia|lia]).
      assert (Hpow:131072 * 2^149 <= 2^167) by (vm_compute;discriminate).
      lia. }
    assert (Hstep:budget_ceil (N + E) 16777216 + 2^148 <= N / 8388608 + 2^149).
    { unfold budget_ceil.
      assert (H1:(N + E + 16777216 - 1) / 16777216 <= (2 * N + 2^168) / 16777216)
        by (apply Z.div_le_mono;assert (2^167 + 16777216 <= 2^168) by (vm_compute;discriminate);lia).
      assert (H2:(2 * N + 2^168) / 16777216 = (2 * N) / 16777216 + 2^144)
        by (replace (2^168) with (2^144 * 16777216) by reflexivity;rewrite Z.div_add;lia).
      assert (H3:(2 * N) / 16777216 = N / 8388608)
        by (replace 16777216 with (2 * 8388608) by reflexivity;rewrite Z.div_mul_cancel_l;lia).
      assert (H4:2^144 + 2^148 <= 2^149) by (vm_compute;discriminate).
      lia. }
    replace (Z.of_nat (S c) * (N / 8388608 + 2^149))
      with (Z.of_nat c * (N / 8388608 + 2^149) + (N / 8388608 + 2^149))
      by (rewrite Nat2Z.inj_succ; ring).
    lia.
Qed.

Lemma wide_chain_room : forall c N,
  Z.of_nat c <= 131072 -> 0 <= N <= 2^420 ->
  accumulation_error_budget c 16777216 (2^148) N <= 2^416.
Proof.
  intros c N Hc [Hn0 Hn1].
  pose proof (wide_accumulation_bound c N Hn0 Hc) as Hb.
  assert (Hdiv:N / 8388608 <= 2^397)
    by (apply Z.div_le_upper_bound;[lia|assert (2^420 <= 8388608 * 2^397) by (vm_compute;discriminate);lia]).
  assert (Hdiv0:0 <= N / 8388608) by (apply Z.div_pos;lia).
  assert (Hm:Z.of_nat c * (N / 8388608 + 2^149) <= 131072 * (2^397 + 2^149))
    by (apply Z.mul_le_mono_nonneg;[lia|lia|assert (0 <= 2^149) by (apply Z.pow_nonneg;lia);lia|lia]).
  assert (Hk:131072 * (2^397 + 2^149) <= 2^416) by (vm_compute;discriminate).
  lia.
Qed.

Lemma wide_pair_room : forall Ll Lr cl cr vl vr,
  rounded_reduction_tree 16777216 (2^148) Ll cl vl -> rounded_reduction_tree 16777216 (2^148) Lr cr vr ->
  Z.of_nat (cl + cr) <= 131072 -> reduction_terms_norm Ll + reduction_terms_norm Lr <= 2^420 ->
  Z.abs (vl + vr) <= 2^425.
Proof.
  intros Ll Lr cl cr vl vr Tl Tr C N.
  pose proof (rounded_tree_error 16777216 (2^148) _ _ _ ltac:(lia) ltac:(apply Z.pow_nonneg;lia) Tl) as El.
  pose proof (rounded_tree_error 16777216 (2^148) _ _ _ ltac:(lia) ltac:(apply Z.pow_nonneg;lia) Tr) as Er.
  pose proof (reduction_terms_sum_bounded Ll);pose proof (reduction_terms_sum_bounded Lr).
  pose proof (reduction_terms_norm_nonnegative Ll);pose proof (reduction_terms_norm_nonnegative Lr).
  pose proof (tree_budget_children cl cr 16777216 (2^148) (reduction_terms_norm Ll) (reduction_terms_norm Lr)
    ltac:(lia) ltac:(apply Z.pow_nonneg;lia) ltac:(lia) ltac:(lia)).
  pose proof (wide_chain_room (cl + cr) (reduction_terms_norm Ll + reduction_terms_norm Lr) C ltac:(lia)).
  assert (Hpow:2^420 + 2^416 <= 2^425) by (vm_compute;discriminate).
  lia.
Qed.

Lemma wide_chain_finite_trace : forall L,
  Forall (fun t => term_finiteb t = true) L -> Z.of_nat (length L) <= 131072 ->
  reduction_terms_norm (map term_product L) <= 2^420 ->
  exists u, floating_finite_units Binary32 (fma_chain 0 L) = Some u /\
    rounded_reduction_tree 16777216 (2^148) (0 :: map term_product L) (length L) (2^149 * u).
Proof.
  induction L as [|t L IH] using rev_ind;intros Fin Len Norm.
  - exists 0;split;[reflexivity|].
    replace (2^149 * 0) with 0 by ring;apply RoundedTreeLeaf.
  - apply Forall_app in Fin as [FinL FinT];inversion FinT as [|? ? Ft _];subst.
    rewrite length_app in Len;cbn in Len.
    rewrite map_app,reduction_terms_norm_append in Norm;cbn [map reduction_terms_norm] in Norm.
    pose proof (reduction_terms_norm_nonnegative (map term_product L)) as N0.
    pose proof (Z.abs_nonneg (term_product t)).
    destruct (IH FinL ltac:(lia) ltac:(lia)) as [uc [Uc Trace]].
    unfold term_finiteb in Ft.
    destruct (floating_finite_units Binary32 (fst t)) as [ua|] eqn:Ua;[|discriminate].
    destruct (floating_finite_units Binary32 (snd t)) as [ub|] eqn:Ub;[|discriminate].
    assert (P:term_product t = ua * ub) by (unfold term_product;rewrite Ua,Ub;reflexivity).
    assert (Room:Z.abs (ua * ub + 2^149 * uc) <= 2^425).
    { replace (ua * ub + 2^149 * uc) with (2^149 * uc + ua * ub) by ring;rewrite <-P.
      apply (wide_pair_room _ [term_product t] _ 0 _ _ Trace (RoundedTreeLeaf _ _ _));cbn [reduction_terms_norm];lia. }
    destruct (fp32_fma_word_units (fst t) (snd t) (fma_chain 0 L) ua ub uc Ua Ub Uc Room) as [un [Un Local]].
    exists un;split;[rewrite fma_chain_snoc;exact Un|].
    replace (0 :: map term_product (L ++ [t])) with ((0 :: map term_product L) ++ [term_product t])
      by (rewrite map_app;reflexivity).
    replace (length (L ++ [t])) with (S (length L + 0)) by (rewrite length_app;cbn;lia).
    apply RoundedTreeJoin with (left_value:=2^149 * uc) (right_value:=term_product t);
      [exact Trace|apply RoundedTreeLeaf|rewrite P;exact Local].
Qed.

Lemma wide_tree_finite_trace : forall lanes t,
  Forall (fun x => term_finiteb x = true) (tree_terms lanes t) ->
  Z.of_nat (length (tree_terms lanes t)) <= 65536 ->
  reduction_terms_norm (map term_product (tree_terms lanes t)) <= 2^420 ->
  exists u, floating_finite_units Binary32 (tree_value lanes t) = Some u /\
    ((tree_terms lanes t = [] /\ u = 0) \/
     (tree_terms lanes t <> [] /\ exists Lv c, rounded_reduction_tree 16777216 (2^148) Lv c (2^149 * u) /\
        reduction_terms_sum Lv = reduction_terms_sum (map term_product (tree_terms lanes t)) /\
        reduction_terms_norm Lv = reduction_terms_norm (map term_product (tree_terms lanes t)) /\
        (c + 1 <= 2 * length (tree_terms lanes t))%nat)).
Proof.
  intros lanes t;induction t as [l|tl IHl tr IHr];intros Fin Len Norm.
  - rewrite tree_terms_leaf in *;unfold tree_value;cbn [join_eval].
    destruct (lanes l) as [|x xs] eqn:E.
    + exists 0;split;[reflexivity|left;auto].
    + destruct (wide_chain_finite_trace (x :: xs) Fin ltac:(lia) Norm) as [u [U Trace]].
      exists u;split;[exact U|right;split;[discriminate|]].
      exists (0 :: map term_product (x :: xs)),(length (x :: xs));split;[exact Trace|].
      cbn [reduction_terms_sum reduction_terms_norm length];repeat split;lia.
  - rewrite tree_terms_node in Fin,Len,Norm;apply Forall_app in Fin as [Fl Fr].
    rewrite length_app in Len;rewrite map_app,reduction_terms_norm_append in Norm.
    pose proof (reduction_terms_norm_nonnegative (map term_product (tree_terms lanes tl))).
    pose proof (reduction_terms_norm_nonnegative (map term_product (tree_terms lanes tr))).
    destruct (IHl Fl ltac:(lia) ltac:(lia)) as [ul [Ul Cl]].
    destruct (IHr Fr ltac:(lia) ltac:(lia)) as [ur [Ur Cr]].
    unfold tree_value;cbn [join_eval];fold (tree_value lanes tl) (tree_value lanes tr).
    rewrite tree_terms_node.
    destruct Cl as [[El ->]|[El [Ll [cl [Tl [Sl [Nl Kl]]]]]]];
      destruct Cr as [[Er ->]|[Er [Lr [cr [Tr [Sr [Nr Kr]]]]]]].
    + exists 0;split;[apply fp32_add_word_zero_right;[exact Ul|exact Ur|cbn;lia]|left;rewrite El,Er;auto].
    + exists ur;split.
      * apply fp32_add_word_zero_left;[exact Ul|exact Ur|].
        replace (2^149 * ur) with (0 + 2^149 * ur) by ring.
        apply (wide_pair_room [0] Lr 0 cr _ _ (RoundedTreeLeaf _ _ _) Tr);cbn [reduction_terms_norm];lia.
      * right;rewrite El;cbn [app];split;[exact Er|exists Lr,cr;auto].
    + exists ul;split.
      * apply fp32_add_word_zero_right;[exact Ul|exact Ur|].
        replace (2^149 * ul) with (2^149 * ul + 0) by ring.
        apply (wide_pair_room Ll [0] cl 0 _ _ Tl (RoundedTreeLeaf _ _ _));cbn [reduction_terms_norm];lia.
      * right;rewrite Er,app_nil_r;split;[exact El|exists Ll,cl;auto].
    + assert (Room:Z.abs (2^149 * ul + 2^149 * ur) <= 2^425) by (apply (wide_pair_room Ll Lr cl cr _ _ Tl Tr);lia).
      destruct (fp32_add_word_units _ _ ul ur Ul Ur Room) as [un [Un Local]].
      exists un;split;[exact Un|right].
      split;[destruct (tree_terms lanes tl);[contradiction|discriminate]|].
      exists (Ll ++ Lr),(S (cl + cr));split.
      * apply RoundedTreeJoin with (left_value:=2^149 * ul) (right_value:=2^149 * ur);[exact Tl|exact Tr|exact Local].
      * rewrite map_app,reduction_terms_sum_append,reduction_terms_norm_append,
          reduction_terms_sum_append,reduction_terms_norm_append,Sl,Sr,Nl,Nr,length_app;repeat split;lia.
Qed.

Theorem reassociated_fma_wide_chains_budget : forall (terms:list (Z * Z)) (assign:nat -> nat) (P:nat) (tree:join_tree),
  Forall (fun t => term_finiteb t = true) terms ->
  Z.of_nat (length terms) <= 65536 ->
  term_units_norm terms <= 2^420 ->
  Permutation (join_leaves tree) (seq 0 P) ->
  (forall i, (i < length terms)%nat -> (assign i < P)%nat) ->
  floating_budget_equiv Binary32
    (reassociated_fma_limit (length terms) (term_units_norm terms))
    (fma_chain 0 terms)
    (reassociated_candidate assign tree terms).
Proof.
  intros terms assign P tree FinF Len Norm Leaves Assign.
  set (lanes:=fun l => lane_terms assign l terms).
  assert (Perm:Permutation (tree_terms lanes tree) terms) by exact (lane_terms_permutation assign P terms tree Leaves Assign).
  assert (Candidate:reassociated_candidate assign tree terms = tree_value lanes tree) by reflexivity.
  rewrite Candidate.
  assert (FinT:Forall (fun t => term_finiteb t = true) (tree_terms lanes tree)) by exact (forall_perm _ _ _ Perm FinF).
  assert (LenT:length (tree_terms lanes tree) = length terms) by exact (Permutation_length Perm).
  pose proof (Permutation_map term_product Perm) as PermP.
  destruct (reduction_terms_permutation _ _ PermP) as [SumT NormT].
  unfold term_units_norm in *.
  pose proof (reduction_terms_norm_nonnegative (map term_product terms)) as N0.
  destruct (wide_chain_finite_trace terms FinF ltac:(lia) Norm) as [us [Us Ts]].
  destruct (wide_tree_finite_trace lanes tree FinT ltac:(lia) ltac:(rewrite NormT;exact Norm)) as [uc [Uc Cc]].
  assert (Bnonneg:0 <= reassociated_fma_limit (length terms) (reduction_terms_norm (map term_product terms))).
  { unfold reassociated_fma_limit;destruct (length terms);[lia|].
    apply Z.div_pos;[|lia].
    pose proof (accumulation_error_nonnegative (S n) 16777216 (2^148) (reduction_terms_norm (map term_product terms))
      ltac:(lia) ltac:(apply Z.pow_nonneg;lia) N0).
    pose proof (accumulation_error_nonnegative (2 * S n - 1) 16777216 (2^148) (reduction_terms_norm (map term_product terms))
      ltac:(lia) ltac:(apply Z.pow_nonneg;lia) N0);lia. }
  split;[exact Bnonneg|split;[apply fma_chain_valid,raw_zero_valid|split;[apply tree_value_valid|right;exists us,uc;split;[exact Us|split;[exact Uc|]]]]].
  destruct (length terms) as [|n] eqn:Ln.
  - destruct terms;[|discriminate];cbn in Us;inversion Us;subst us.
    destruct Cc as [[_ ->]|[Ne _]];[cbn;lia|exfalso;apply Ne;apply length_zero_iff_nil;lia].
  - destruct Cc as [[E _]|[E [Lv [c [Tc [Sc [Nc Kc]]]]]]];[rewrite E in LenT;cbn in LenT;lia|].
    pose proof (rounded_tree_error 16777216 (2^148) _ _ _ ltac:(lia) ltac:(apply Z.pow_nonneg;lia) Ts) as Es.
    pose proof (rounded_tree_error 16777216 (2^148) _ _ _ ltac:(lia) ltac:(apply Z.pow_nonneg;lia) Tc) as Ec.
    cbn [reduction_terms_sum reduction_terms_norm] in Es;rewrite Z.add_0_l in Es.
    replace (Z.abs 0 + reduction_terms_norm (map term_product terms)) with (reduction_terms_norm (map term_product terms)) in Es by (cbn;lia).
    rewrite Sc,Nc,SumT,NormT in Ec.
    pose proof (tree_budget_count_monotone c (2 * S n - 1) 16777216 (2^148) (reduction_terms_norm (map term_product terms))
      ltac:(lia) ltac:(lia) ltac:(apply Z.pow_nonneg;lia) N0) as Emono.
    unfold reassociated_fma_limit.
    eapply (finite_outputs_budget (2^149) _ _ (reduction_terms_sum (map term_product terms)));[lia|exact Es|lia].
Qed.

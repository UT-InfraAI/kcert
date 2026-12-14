(** * Error budget of a reassociated FP32 FMA accumulation truncated to FP16.
    Extends [ReassociatedFmaChains] to term counts up to 65536 and adds the
    final nearest-even FP32 -> FP16 truncation under a norm bound that excludes
    FP16 overflow ([norm <= 2^313], i.e., sum |a*b| <= 32768).
    No IR semantics are involved; this is pure word-level arithmetic. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Sorting.Permutation Bool.Bool Arith.PeanoNat
 Lia Lra Floats.SpecFloat.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Binary.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingConversions FloatingResult FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Spec.numerics Require Import FloatingUnits FloatingArithmetic FlocqBridge FloatingComputeBridge FloatingConversionBridge
 FloatingRounding FloatingOutput FloatingApproxRounding.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Analyses.base Require Import RoundedReductionTree.
From Kcert.Analyses.numerics Require Import Tf32SourceChain ReassociatedFmaChains.
Import ListNotations.
Open Scope Z_scope.

Definition fp16_trunc_word (w:Z) : Z :=
  match floating_compute_format Binary32 Binary16 NearestEven w with Some r=>r | None=>0%Z end.

(** ** Elementary step bound for up to 131072 roundings and norm <= 2^313 *)
Lemma awq_accumulation_bound : forall steps norm,
  Z.of_nat steps <= 131072 -> 0 <= norm <= 2^313 ->
  accumulation_error_budget steps 16777216 (2^148) norm <= Z.of_nat steps * 2^291.
Proof.
  induction steps as [|n IH];intros norm Steps Norm;cbn [accumulation_error_budget];[lia|].
  specialize (IH norm ltac:(lia) Norm).
  set (e:=accumulation_error_budget n 16777216 (2^148) norm) in *.
  assert (P291:0 < 2^291) by (apply Z.pow_pos_nonneg;lia).
  assert (Ebound:e <= 2^308).
  { assert (H1:Z.of_nat n <= 2^17) by (change (2^17) with 131072;lia).
    assert (H2:Z.of_nat n * 2^291 <= 2^17 * 2^291) by (apply Z.mul_le_mono_nonneg_r;lia).
    rewrite <-Z.pow_add_r in H2 by lia;change (17 + 291) with 308 in H2;lia. }
  assert (CeilBound:budget_ceil (norm + e) 16777216 <= 2^290).
  { unfold budget_ceil;apply Z.div_le_upper_bound;[lia|].
    change 16777216 with (2^24);rewrite <-Z.pow_add_r by lia;change (24 + 290) with 314.
    assert (P308:0 < 2^308) by (apply Z.pow_pos_nonneg;lia).
    assert (H24:2^24 <= 2^308) by (apply Z.pow_le_mono_r;lia).
    assert (H313:2^313 = 32 * 2^308) by (change 32 with (2^5);rewrite <-Z.pow_add_r by lia;reflexivity).
    assert (H314:2^314 = 64 * 2^308) by (change 64 with (2^6);rewrite <-Z.pow_add_r by lia;reflexivity).
    lia. }
  assert (StepBound:budget_ceil (norm + e) 16777216 + 2^148 <= 2^291).
  { assert (P148:2^148 <= 2^290) by (apply Z.pow_le_mono_r;lia).
    assert (H291:2^291 = 2 * 2^290) by (replace (2^291) with (2^1 * 2^290) by (rewrite <-Z.pow_add_r by lia;reflexivity);reflexivity).
    lia. }
  rewrite Nat2Z.inj_succ;set (Q:=2^291) in *;lia.
Qed.

Lemma awq_chain_room : forall count norm,
  Z.of_nat count <= 131072 -> 0 <= norm <= 2^313 ->
  norm + accumulation_error_budget count 16777216 (2^148) norm <= 33792 * 2^298.
Proof.
  intros count norm Count Norm.
  pose proof (awq_accumulation_bound count norm Count Norm) as B.
  assert (P291:0 < 2^291) by (apply Z.pow_pos_nonneg;lia).
  assert (H1:Z.of_nat count * 2^291 <= 2^17 * 2^291) by (apply Z.mul_le_mono_nonneg_r;[lia|change (2^17) with 131072;lia]).
  assert (H2:2^17 * 2^291 = 1024 * 2^298).
  { change 1024 with (2^10);rewrite <-!Z.pow_add_r by lia;reflexivity. }
  assert (H3:2^313 = 32768 * 2^298).
  { change 32768 with (2^15);rewrite <-Z.pow_add_r by lia;reflexivity. }
  set (P:=2^298) in *;lia.
Qed.

Lemma awq_room_fp32 : 33792 * 2^298 <= 2^425.
Proof.
  assert (P:0 <= 2^298) by (apply Z.pow_nonneg;lia).
  assert (H1:33792 * 2^298 <= 2^16 * 2^298) by (apply Z.mul_le_mono_nonneg_r;[exact P|lia]).
  rewrite <-Z.pow_add_r in H1 by lia;change (16 + 298) with 314 in H1.
  assert (H2:2^314 <= 2^425) by (apply Z.pow_le_mono_r;lia);lia.
Qed.

Lemma awq_pair_room : forall Ll Lr cl cr vl vr,
  rounded_reduction_tree 16777216 (2^148) Ll cl vl -> rounded_reduction_tree 16777216 (2^148) Lr cr vr ->
  Z.of_nat (cl + cr) <= 131072 -> reduction_terms_norm Ll + reduction_terms_norm Lr <= 2^313 ->
  Z.abs (vl + vr) <= 2^425.
Proof.
  intros Ll Lr cl cr vl vr Tl Tr C N.
  pose proof (rounded_tree_error 16777216 (2^148) _ _ _ ltac:(lia) ltac:(apply Z.pow_nonneg;lia) Tl) as El.
  pose proof (rounded_tree_error 16777216 (2^148) _ _ _ ltac:(lia) ltac:(apply Z.pow_nonneg;lia) Tr) as Er.
  pose proof (reduction_terms_sum_bounded Ll);pose proof (reduction_terms_sum_bounded Lr).
  pose proof (reduction_terms_norm_nonnegative Ll);pose proof (reduction_terms_norm_nonnegative Lr).
  pose proof (tree_budget_children cl cr 16777216 (2^148) (reduction_terms_norm Ll) (reduction_terms_norm Lr)
    ltac:(lia) ltac:(apply Z.pow_nonneg;lia) ltac:(lia) ltac:(lia)).
  pose proof (awq_chain_room (cl + cr) (reduction_terms_norm Ll + reduction_terms_norm Lr) C ltac:(lia)).
  pose proof awq_room_fp32.
  lia.
Qed.

(** ** Finite traces up to 65536 terms with norm <= 2^313 *)
Lemma awq_chain_finite_trace : forall L,
  Forall (fun t=>term_finiteb t=true) L -> Z.of_nat (length L) <= 131072 ->
  reduction_terms_norm (map term_product L) <= 2^313 ->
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
      apply (awq_pair_room _ [term_product t] _ 0 _ _ Trace (RoundedTreeLeaf _ _ _));cbn [reduction_terms_norm];lia. }
    destruct (fp32_fma_word_units (fst t) (snd t) (fma_chain 0 L) ua ub uc Ua Ub Uc Room) as [un [Un Local]].
    exists un;split;[rewrite fma_chain_snoc;exact Un|].
    replace (0 :: map term_product (L ++ [t])) with ((0 :: map term_product L) ++ [term_product t])
      by (rewrite map_app;reflexivity).
    replace (length (L ++ [t])) with (S (length L + 0)) by (rewrite length_app;cbn;lia).
    apply RoundedTreeJoin with (left_value:=2^149 * uc) (right_value:=term_product t);
      [exact Trace|apply RoundedTreeLeaf|rewrite P;exact Local].
Qed.

Lemma awq_tree_finite_trace : forall lanes t,
  Forall (fun x=>term_finiteb x=true) (tree_terms lanes t) -> Z.of_nat (length (tree_terms lanes t)) <= 65536 ->
  reduction_terms_norm (map term_product (tree_terms lanes t)) <= 2^313 ->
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
    + destruct (awq_chain_finite_trace (x::xs) Fin ltac:(lia) Norm) as [u [U Trace]].
      exists u;split;[exact U|right;split;[discriminate|]].
      exists (0 :: map term_product (x::xs)), (length (x::xs));split;[exact Trace|].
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
        apply (awq_pair_room [0] Lr 0 cr _ _ (RoundedTreeLeaf _ _ _) Tr);cbn [reduction_terms_norm];lia.
      * right;rewrite El;cbn [app];split;[exact Er|exists Lr,cr;auto].
    + exists ul;split.
      * apply fp32_add_word_zero_right;[exact Ul|exact Ur|].
        replace (2^149 * ul) with (2^149 * ul + 0) by ring.
        apply (awq_pair_room Ll [0] cl 0 _ _ Tl (RoundedTreeLeaf _ _ _));cbn [reduction_terms_norm];lia.
      * right;rewrite Er,app_nil_r;split;[exact El|exists Ll,cl;auto].
    + assert (Room:Z.abs (2^149 * ul + 2^149 * ur) <= 2^425) by (apply (awq_pair_room Ll Lr cl cr _ _ Tl Tr);lia).
      destruct (fp32_add_word_units _ _ ul ur Ul Ur Room) as [un [Un Local]].
      exists un;split;[exact Un|right;split].
      * destruct (tree_terms lanes tl);[contradiction|discriminate].
      * exists (Ll ++ Lr), (S (cl + cr));split;[exact (RoundedTreeJoin _ _ _ _ _ _ _ _ _ Tl Tr Local)|].
        rewrite map_app,reduction_terms_sum_append,reduction_terms_sum_append,reduction_terms_norm_append,
          reduction_terms_norm_append,length_app,Sl,Sr,Nl,Nr.
        repeat split;lia.
Qed.

(** ** FP32 -> FP16 truncation in 2^-298 units *)
Lemma fp32_below_half_overflow : forall w u,
  floating_finite_units Binary32 w = Some u ->
  Z.abs (2^149 * u) <= 33792 * 2^298 ->
  reference_below_overflow Binary16 NearestEven (reference_real Binary32 (reference_from_bits Binary32 w)) = true.
Proof.
  intros w u Units Bound.
  destruct (finite_units_reference Binary32 w u Units) as [_ Real].
  unfold reference_below_overflow;apply Rlt_bool_true.
  rewrite Real;change (floating_unit_exponent Binary32) with (-149).
  assert (Ubound:Z.abs u <= 33792 * 2^149).
  { assert (P:0 < 2^149) by (apply Z.pow_pos_nonneg;lia).
    rewrite Z.abs_mul,(Z.abs_eq (2^149)) in Bound by lia.
    replace (33792 * 2^298) with (2^149 * (33792 * 2^149)) in Bound by (replace (2^298) with (2^149 * 2^149) by reflexivity;ring).
    apply (Z.mul_le_mono_pos_l _ _ (2^149) P);exact Bound. }
  assert (Rbound:(Rabs (IZR u * bpow radix2 (-149)) <= 33792)%R).
  { rewrite Rabs_mult,(Rabs_pos_eq (bpow radix2 (-149))) by apply bpow_ge_0.
    rewrite <-abs_IZR.
    apply IZR_le in Ubound;rewrite mult_IZR,(IZR_Zpower radix2) in Ubound by lia.
    apply Rmult_le_reg_r with (bpow radix2 149);[apply bpow_gt_0|].
    rewrite Rmult_assoc,<-bpow_plus;change (-149 + 149) with 0;cbn [bpow];rewrite Rmult_1_r.
    exact Ubound. }
  assert (HalfBound:(Rabs (reference_round Binary16 NearestEven (IZR u * bpow radix2 (-149))) <= IZR 49152)%R).
  { unfold reference_round;apply abs_round_le_generic.
    - apply FLT_exp_valid;reflexivity.
    - apply BinarySingleNaN.valid_rnd_round_mode.
    - replace (IZR 49152) with (F2R (Float radix2 3 14)) by (unfold F2R;cbn;lra).
      apply generic_format_F2R;intros _;unfold cexp,SpecFloat.fexp,SpecFloat.emin,FLT_exp;
        change (reference_precision Binary16) with 11;change (reference_emax Binary16) with 16;
        cbn [Fnum Fexp];rewrite mag_F2R_Zdigits by discriminate;change (Zdigits radix2 3) with 2;lia.
    - eapply Rle_trans;[exact Rbound|lra]. }
  change (reference_emax Binary16) with 16;change (bpow radix2 16) with 65536%R;lra.
Qed.

Theorem fp32_to_fp16_trunc_units_error : forall w u ideal norm err,
  floating_finite_units Binary32 w = Some u ->
  Z.abs (2^149 * u) <= 33792 * 2^298 ->
  Z.abs ideal <= norm -> Z.abs (2^149 * u - ideal) <= err ->
  exists h, floating_finite_units Binary16 (fp16_trunc_word w) = Some h /\
    floating_raw_valid Binary16 (fp16_trunc_word w) /\
    Z.abs (2^274 * h - ideal) <= final_rounding_budget 2048 (2^273) norm err.
Proof.
  intros w u ideal norm err Units Bound Hnorm Herr.
  assert (Valid:floating_raw_valid Binary32 w) by exact (finite_units_valid _ _ _ Units).
  destruct (finite_units_reference Binary32 w u Units) as [Finite Real].
  pose proof (fp32_below_half_overflow w u Units Bound) as Head.
  destruct (floating_compute_format_total Binary32 Binary16 NearestEven w Valid) as [res Res].
  assert (Trunc:fp16_trunc_word w = res) by (unfold fp16_trunc_word;rewrite Res;reflexivity).
  rewrite Trunc.
  destruct (compute_format_finite Binary32 Binary16 NearestEven w res Valid Finite Head Res)
    as [ResValid [ResFinite Rounded]].
  destruct (finite_units_complete Binary16 res ResValid ResFinite) as [h Hh].
  exists h;split;[exact Hh|split;[exact ResValid|]].
  assert (Err:2048 * Z.abs (2^274 * h - 2^149 * u) <= Z.abs (2^149 * u) + 2048 * 2^273).
  { apply (reference_nearest_integer_underflow Binary16 (-298) (2^149 * u) (2^274 * h) (2^273)).
    - change (bpow radix2 (-25) <= IZR (2^273) * bpow radix2 (-298))%R.
      rewrite (IZR_Zpower radix2) by lia;rewrite <-bpow_plus.
      replace (273 + (-298)) with (-25) by ring;apply Rle_refl.
    - destruct (finite_units_reference Binary16 res h Hh) as [_ ResReal].
      rewrite Real,ResReal in Rounded;change (floating_unit_exponent Binary32) with (-149) in Rounded;
        change (floating_unit_exponent Binary16) with (-24) in Rounded.
      replace (IZR (2^149 * u) * bpow radix2 (-298))%R with (IZR u * bpow radix2 (-149))%R.
      2:{ rewrite mult_IZR,(IZR_Zpower radix2) by lia.
          replace (bpow radix2 149 * IZR u * bpow radix2 (-298))%R with (IZR u * (bpow radix2 149 * bpow radix2 (-298)))%R by ring.
          rewrite <-bpow_plus;replace (149 + (-298)) with (-149) by ring;reflexivity. }
      replace (IZR (2^274 * h) * bpow radix2 (-298))%R with (IZR h * bpow radix2 (-24))%R.
      2:{ rewrite mult_IZR,(IZR_Zpower radix2) by lia.
          replace (bpow radix2 274 * IZR h * bpow radix2 (-298))%R with (IZR h * (bpow radix2 274 * bpow radix2 (-298)))%R by ring.
          rewrite <-bpow_plus;replace (274 + (-298)) with (-24) by ring;reflexivity. }
      symmetry;exact Rounded. }
  apply final_rounding_error with (value:=2^149 * u);[lia|exact Hnorm|exact Herr|exact Err].
Qed.

(** ** Main FP16-output theorem
    For any finite FMA term list of length [0 < K <= 65536] whose exact product norm
    satisfies [term_units_norm terms <= 2^313] (i.e. sum |a*b| <= 32768), the
    FP32-to-FP16 truncated serial chain and the FP32-to-FP16 truncated reassociated
    lane-tree candidate are both finite FP16 words within
    [reassociated_fma_fp16_output_budget (length terms) (term_units_norm terms)]
    FP16 subnormal units (units of [2^-24]). *)
Theorem reassociated_fma_fp16_chains_budget : forall (terms:list (Z*Z)) (assign:nat->nat) (P:nat) (tree:join_tree),
  Forall (fun t=>term_finiteb t=true) terms ->
  0 < Z.of_nat (length terms) <= 65536 ->
  term_units_norm terms <= 2^313 ->
  Permutation (join_leaves tree) (seq 0 P) ->
  (forall i,(i < length terms)%nat -> (assign i < P)%nat) ->
  floating_budget_equiv Binary16
    (reassociated_fma_fp16_output_budget (length terms) (term_units_norm terms))
    (fp16_trunc_word (fma_chain 0 terms))
    (fp16_trunc_word (reassociated_candidate assign tree terms)).
Proof.
  intros terms assign P tree FinF Len Norm Leaves Assign.
  set (lanes:=fun l=>lane_terms assign l terms).
  assert (Perm:Permutation (tree_terms lanes tree) terms) by exact (lane_terms_permutation assign P terms tree Leaves Assign).
  assert (Candidate:reassociated_candidate assign tree terms = tree_value lanes tree) by reflexivity.
  rewrite Candidate.
  assert (FinT:Forall (fun t=>term_finiteb t=true) (tree_terms lanes tree)) by exact (forall_perm _ _ _ Perm FinF).
  assert (LenT:length (tree_terms lanes tree) = length terms) by exact (Permutation_length Perm).
  pose proof (Permutation_map term_product Perm) as PermP.
  destruct (reduction_terms_permutation _ _ PermP) as [SumT NormT].
  unfold term_units_norm in *.
  pose proof (reduction_terms_norm_nonnegative (map term_product terms)) as N0.
  pose proof (reduction_terms_sum_bounded (map term_product terms)) as Sbound.
  destruct (awq_chain_finite_trace terms FinF ltac:(lia) Norm) as [us [Us Ts]].
  destruct (awq_tree_finite_trace lanes tree FinT ltac:(lia) ltac:(rewrite NormT;exact Norm)) as [uc [Uc Cc]].
  destruct (length terms) as [|n] eqn:Ln;[lia|].
  destruct Cc as [[E _]|[E [Lv [c [Tc [Sc [Nc Kc]]]]]]].
  - rewrite E in LenT;cbn in LenT;lia.
  - pose proof (rounded_tree_error 16777216 (2^148) _ _ _ ltac:(lia) ltac:(apply Z.pow_nonneg;lia) Ts) as Es.
    pose proof (rounded_tree_error 16777216 (2^148) _ _ _ ltac:(lia) ltac:(apply Z.pow_nonneg;lia) Tc) as Ec.
    cbn [reduction_terms_sum reduction_terms_norm] in Es.
    rewrite Z.add_0_l in Es.
    replace (Z.abs 0 + reduction_terms_norm (map term_product terms)) with (reduction_terms_norm (map term_product terms))
      in Es by (cbn;lia).
    rewrite Sc,Nc,SumT,NormT in Ec.
    pose proof (tree_budget_count_monotone c (2 * S n - 1) 16777216 (2^148) (reduction_terms_norm (map term_product terms))
      ltac:(lia) ltac:(lia) ltac:(apply Z.pow_nonneg;lia) N0) as Emono.
    assert (RoomS:Z.abs (2^149 * us) <= 33792 * 2^298).
    { pose proof (awq_chain_room (S n) (reduction_terms_norm (map term_product terms)) ltac:(lia) ltac:(lia));lia. }
    assert (RoomC:Z.abs (2^149 * uc) <= 33792 * 2^298).
    { pose proof (awq_chain_room (2 * S n - 1) (reduction_terms_norm (map term_product terms)) ltac:(lia) ltac:(lia));lia. }
    destruct (fp32_to_fp16_trunc_units_error _ us (reduction_terms_sum (map term_product terms))
      (reduction_terms_norm (map term_product terms)) (reassociated_fma_step_budget (S n) (reduction_terms_norm (map term_product terms)))
      Us RoomS Sbound Es) as [hs [Hs [Vs ErrS]]].
    destruct (fp32_to_fp16_trunc_units_error _ uc (reduction_terms_sum (map term_product terms))
      (reduction_terms_norm (map term_product terms)) (reassociated_fma_step_budget (2 * S n - 1) (reduction_terms_norm (map term_product terms)))
      Uc RoomC Sbound ltac:(unfold reassociated_fma_step_budget;lia)) as [hc [Hc [Vc ErrC]]].
    split;[apply reassociated_fma_fp16_output_budget_nonnegative;exact N0|].
    split;[exact Vs|split;[exact Vc|right;exists hs,hc;split;[exact Hs|split;[exact Hc|]]]].
    cbn [reassociated_fma_fp16_output_budget].
    eapply (finite_outputs_budget (2^274) _ _ (reduction_terms_sum (map term_product terms)));[lia|exact ErrS|exact ErrC].
Qed.

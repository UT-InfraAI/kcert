(** Chained native TF32 instructions under a TF32 m16n8k8 device premise.
    Every theorem that uses the hardware takes the device premise
    [mma_tf32_numerical_conformance params native] of a profile [params] as an
    explicit hypothesis (#561). A profile is admissible when its instruction
    has eight products per output and its allowances leave headroom at the
    default limits: with at most 576 chained instructions and a total norm of
    at most [2^423] units (2^125), every instruction input is inside the
    guard, so the composed budget of [mma_tf32_chain_error] applies.

    The A100 envelope is an admissible profile. The A100 theorems keep their
    names and statements over [a100_mma_tf32_numerical_conformance native]
    and are instances of the profile theorems. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
Import ListNotations.
Open Scope Z_scope.

Inductive native_pairs_chain (native:mma_tf32_dot->Z->Prop) : list (list Z*list Z) -> Z -> Z -> Prop :=
| NativePairsDone : forall seed,native_pairs_chain native [] seed seed
| NativePairsStep : forall lhs rhs rest seed middle final,
    native {|mma_tf32_left:=lhs;mma_tf32_right:=rhs;mma_tf32_accumulator:=seed|} middle ->
    native_pairs_chain native rest middle final ->
    native_pairs_chain native ((lhs,rhs)::rest) seed final.

Definition tc_norm_limit : Z := 3*2^423.
Definition tc_chain_limit : nat := 2304.

(** ** Profile parameters (#561) *)
Definition tc_budget (params:mma_tf32_parameters) allowances norm :=
  accumulation_error_budget allowances (mma_tf32_denominator params) (mma_tf32_flush_noise params) norm.
(** An (instructions, norm) limit pair with headroom: every instruction input
    of a chain inside it is inside the guard (#444). *)
Definition tc_headroom_within_at params (chain:nat) (limit:Z) :=
  let R:=mma_tf32_rounding_allowances params in
  0<=limit /\ limit+tc_budget params (chain*R) limit+
    tc_budget params R (limit+tc_budget params (chain*R) limit)<=mma_tf32_maximum.
(** A TF32 m16n8k8 profile the chain theorems accept: eight products per
    scalar output, and headroom at the default limits. *)
Definition tc_profile_admissible params :=
  mma_tf32_inner_dimension params=8%nat /\ tc_headroom_within_at params tc_chain_limit tc_norm_limit.
(** The native relation of a profile responds to every accepted input (progress premise). "Accepted" keeps its
    meaning from before #1026: the operands are finite TF32 words of any class, subnormal included, as the device
    returns an output on those too. Only the envelope premise excludes subnormal operands ([mma_tf32_operandb]). *)
Definition mma_tf32_responds_operandb raw := tf32_wordb raw && floating_finiteb raw.
Fixpoint mma_tf32_responds_products lhs rhs : option (list Z) := match lhs,rhs with
  | [],[]=>Some []
  | a::lhs,b::rhs=>
    if mma_tf32_responds_operandb a && mma_tf32_responds_operandb b then
      match floating_finite_units Binary32 a,floating_finite_units Binary32 b,
        mma_tf32_responds_products lhs rhs with
      | Some x,Some y,Some rest=>Some (x*y::rest) | _,_,_=>None end
    else None
  | _,_=>None end.
Definition decode_mma_tf32_responds parameters input :=
  if Nat.eqb (List.length (mma_tf32_left input)) (mma_tf32_inner_dimension parameters) &&
    Nat.eqb (List.length (mma_tf32_right input)) (mma_tf32_inner_dimension parameters) &&
    floating_finiteb (mma_tf32_accumulator input) then
    match floating_finite_units Binary32 (mma_tf32_accumulator input),
      mma_tf32_responds_products (mma_tf32_left input) (mma_tf32_right input) with
    | Some initial,Some products=>Some {|mma_tf32_initial_units:=mma_tf32_seed_scale*initial;
        mma_tf32_product_units:=products|}
    | _,_=>None end
  else None.
Definition mma_tf32_responds_guardb parameters input := match decode_mma_tf32_responds parameters input with
  | Some decoded=>mma_tf32_norm decoded+mma_tf32_error parameters (mma_tf32_norm decoded)<=?mma_tf32_maximum
  | None=>false end.
Definition mma_tf32_native_responds_at params (native:mma_tf32_dot->Z->Prop) :=
  forall input,mma_tf32_responds_guardb params input=true -> exists actual,native input actual.
Lemma mma_tf32_responds_products_of : forall lhs rhs products,
  mma_tf32_products lhs rhs=Some products -> mma_tf32_responds_products lhs rhs=Some products.
Proof.
  induction lhs as [|a lhs IH];intros [|b rhs] products P;try discriminate;[exact P|].
  rewrite mma_tf32_products_cons in P;cbn [mma_tf32_responds_products].
  destruct (mma_tf32_operandb a) eqn:Ea,(mma_tf32_operandb b) eqn:Eb;cbn [andb] in P;try discriminate.
  unfold mma_tf32_operandb in Ea,Eb;unfold mma_tf32_responds_operandb.
  apply Bool.andb_true_iff in Ea as [Ea _];apply Bool.andb_true_iff in Eb as [Eb _];rewrite Ea,Eb;cbn.
  destruct (floating_finite_units Binary32 a),(floating_finite_units Binary32 b);try discriminate.
  destruct (mma_tf32_products lhs rhs) as [rest|] eqn:R;[|discriminate].
  rewrite (IH rhs rest R);exact P.
Qed.
(** An input inside the envelope guard is accepted by the progress premise. *)
Lemma mma_tf32_guard_responds : forall params input,
  mma_tf32_guardb params input=true -> mma_tf32_responds_guardb params input=true.
Proof.
  intros params input G;rewrite mma_tf32_guardb_decode,decode_mma_tf32_dot_eq in G.
  unfold mma_tf32_responds_guardb,decode_mma_tf32_responds.
  destruct (_ && _ && _);[|discriminate].
  destruct (floating_finite_units Binary32 (mma_tf32_accumulator input));[|discriminate].
  destruct (mma_tf32_products (mma_tf32_left input) (mma_tf32_right input)) as [products|] eqn:P;[|discriminate].
  rewrite (mma_tf32_responds_products_of _ _ _ P);exact G.
Qed.

(** ** The A100 instance *)
Definition tc_a100_budget allowances norm := accumulation_error_budget allowances 8388608 (2^172) norm.
Lemma tc_a100_budget_profile : forall allowances norm,
  tc_a100_budget allowances norm=tc_budget a100_mma_tf32_envelope_parameters allowances norm.
Proof. reflexivity. Qed.

Lemma accumulation_error_budget_steps_monotone : forall first second denominator noise norm,
  (first<=second)%nat -> 0<denominator -> 0<=noise -> 0<=norm ->
  accumulation_error_budget first denominator noise norm<=accumulation_error_budget second denominator noise norm.
Proof.
  intros first second denominator noise norm Le Hd Hn Hm;induction Le;[lia|].
  cbn [accumulation_error_budget].
  pose proof (accumulation_error_nonnegative m denominator noise norm Hd Hn Hm).
  pose proof (budget_ceil_nonnegative (norm+accumulation_error_budget m denominator noise norm) denominator ltac:(lia) Hd);lia.
Qed.
(** A concrete bound for every chain the A100 theorems accept: computed once. *)
Definition tc_prior_limit : Z := tc_a100_budget (tc_chain_limit*10) tc_norm_limit.
Lemma tc_headroom_concrete :
  tc_norm_limit+tc_prior_limit+tc_a100_budget 10 (tc_norm_limit+tc_prior_limit)<=mma_tf32_maximum.
Proof. vm_compute;discriminate. Qed.
Definition tc_headroom_within (chain:nat) (limit:Z) :=
  0<=limit /\ limit+tc_a100_budget (chain*10) limit+
    tc_a100_budget 10 (limit+tc_a100_budget (chain*10) limit)<=mma_tf32_maximum.
(** The A100 instances below are checked by conversion against the profile theorems; the
    budget recursion is compared by its arguments, never unfolded (#561). *)
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].
Lemma tc_headroom_within_profile : forall chain limit,
  tc_headroom_within chain limit <-> tc_headroom_within_at a100_mma_tf32_envelope_parameters chain limit.
Proof. reflexivity. Qed.
Lemma tc_headroom_default : tc_headroom_within tc_chain_limit tc_norm_limit.
Proof. split;[unfold tc_norm_limit;lia|vm_compute;discriminate]. Qed.
Theorem a100_tc_profile_admissible : tc_profile_admissible a100_mma_tf32_envelope_parameters.
Proof. split;[reflexivity|exact tc_headroom_default]. Qed.

Lemma floating_finite_units_finiteb : forall raw units,
  floating_finite_units Binary32 raw=Some units -> floating_finiteb raw=true.
Proof.
  intros raw units H;rewrite (floating_finite_units_ieee Binary32 eq_refl) in H;unfold floating_finiteb.
  destruct (floating_raw_validb Binary32 raw) eqn:V;[|discriminate];cbn.
  unfold floating_classify.
  destruct (floating_exponent (floating_unpack Binary32 raw)=?floating_exponent_capacity Binary32-1) eqn:E;[discriminate|].
  destruct (floating_exponent (floating_unpack Binary32 raw)=?0);[destruct (floating_fraction (floating_unpack Binary32 raw)=?0)|];
    cbn in E|-*;rewrite ?E;reflexivity.
Qed.

Definition native_pairs_products (pairs:list (list Z*list Z)) := mma_tf32_chain_products pairs.

Lemma mma_tf32_chain_products_app : forall first second a b,
  mma_tf32_chain_products first=Some a -> mma_tf32_chain_products second=Some b ->
  mma_tf32_chain_products (first++second)=Some (a++b).
Proof. exact (MmaEnvelope.mma_chain_products_app Tf32Numerics.mma_tf32_spec). Qed.

(** ** Profile theorems *)
Section Profile.
Variable params:mma_tf32_parameters.
Hypothesis Inner:mma_tf32_inner_dimension params=8%nat.
Let R:=mma_tf32_rounding_allowances params.
Let Hden:=mma_tf32_denominator_positive params.
Let Hnoise:=mma_tf32_flush_noise_nonnegative params.

Lemma tc_budget_nonnegative : forall allowances norm,0<=norm -> 0<=tc_budget params allowances norm.
Proof. intros;apply accumulation_error_nonnegative;[exact Hden|exact Hnoise|assumption]. Qed.
Lemma tc_budget_monotone : forall allowances first second,first<=second ->
  tc_budget params allowances first<=tc_budget params allowances second.
Proof. intros;apply accumulation_error_budget_monotone;[exact Hden|assumption]. Qed.
Lemma tc_budget_steps_monotone : forall first second norm,(first<=second)%nat -> 0<=norm ->
  tc_budget params first norm<=tc_budget params second norm.
Proof. intros;apply accumulation_error_budget_steps_monotone;[assumption|exact Hden|exact Hnoise|assumption]. Qed.
Lemma tc_budget_error : forall norm,mma_tf32_error params norm=tc_budget params R norm.
Proof. reflexivity. Qed.

(** One guarded step of a chain: the input decodes, is inside the guard, and
    the next prior budget composes. *)
Lemma tc_chain_step_guard : forall (chain:nat) (limit:Z),tc_headroom_within_at params chain limit ->
  forall lhs rhs seed here count ideal norm seed_units,
  List.length lhs=8%nat -> mma_tf32_products lhs rhs=Some here ->
  floating_finite_units Binary32 seed=Some seed_units ->
  0<=norm -> norm<=limit -> (count<=chain)%nat ->
  Z.abs ideal+mma_tf32_abs_sum here<=norm ->
  Z.abs (mma_tf32_seed_scale*seed_units-ideal)<=tc_budget params (count*R) norm ->
  let input:={|mma_tf32_left:=lhs;mma_tf32_right:=rhs;mma_tf32_accumulator:=seed|} in
  decode_mma_tf32_dot params input=
    Some {|mma_tf32_initial_units:=mma_tf32_seed_scale*seed_units;mma_tf32_product_units:=here|} /\
  mma_tf32_guardb params input=true /\
  mma_tf32_error params (Z.abs (mma_tf32_seed_scale*seed_units)+mma_tf32_abs_sum here)<=
    tc_budget params R (norm+tc_budget params (count*R) norm).
Proof.
  intros chain limit [LimitPositive Headroom] lhs rhs seed here count ideal norm seed_units Length Here Seed Hnorm Hlimit Hcount
    Hsum Prior input.
  destruct (mma_tf32_products_length _ _ _ Here) as [_ RightLength].
  set (previous:=tc_budget params (count*R) norm) in *.
  pose proof (mma_tf32_abs_sum_nonnegative here).
  assert (Hp:0<=previous) by (apply tc_budget_nonnegative;lia).
  assert (Local:Z.abs (mma_tf32_seed_scale*seed_units)+mma_tf32_abs_sum here<=norm+previous).
  { pose proof (Z.abs_triangle (mma_tf32_seed_scale*seed_units-ideal) ideal).
    replace (mma_tf32_seed_scale*seed_units-ideal+ideal) with (mma_tf32_seed_scale*seed_units) in H0 by ring;lia. }
  assert (Decode:decode_mma_tf32_dot params input=
    Some {|mma_tf32_initial_units:=mma_tf32_seed_scale*seed_units;mma_tf32_product_units:=here|}).
  { rewrite decode_mma_tf32_dot_eq;cbn [mma_tf32_left mma_tf32_right mma_tf32_accumulator input].
    rewrite RightLength,Length,Inner,(floating_finite_units_finiteb _ _ Seed),Seed,Here;reflexivity. }
  assert (PriorLimit:previous<=tc_budget params (chain*R) limit).
  { unfold previous;eapply Z.le_trans;[apply tc_budget_monotone;exact Hlimit|].
    apply tc_budget_steps_monotone;[apply Nat.mul_le_mono_r;exact Hcount|exact LimitPositive]. }
  split;[exact Decode|split].
  - rewrite mma_tf32_guardb_decode,Decode;apply Z.leb_le.
    unfold mma_tf32_norm;cbn [mma_tf32_initial_units mma_tf32_product_units].
    change (MmaEnvelope.mma_abs_sum here) with (mma_tf32_abs_sum here).
    assert (E:mma_tf32_error params (Z.abs (mma_tf32_seed_scale*seed_units)+mma_tf32_abs_sum here)<=
      tc_budget params R (limit+tc_budget params (chain*R) limit)).
    { rewrite tc_budget_error;apply tc_budget_monotone;lia. }
    fold R in Headroom;lia.
  - rewrite tc_budget_error;apply tc_budget_monotone;exact Local.
Qed.

Lemma native_pairs_chain_general_within_at : forall (chain:nat) (limit:Z),tc_headroom_within_at params chain limit ->
  forall native pairs seed final,
  mma_tf32_numerical_conformance params native ->
  native_pairs_chain native pairs seed final ->
  Forall (fun pair=>List.length (fst pair)=8%nat) pairs ->
  forall products count ideal norm seed_units,
  mma_tf32_chain_products pairs=Some products ->
  floating_finite_units Binary32 seed=Some seed_units ->
  0<=norm -> norm<=limit -> (count+List.length pairs<=chain)%nat ->
  Z.abs ideal+mma_tf32_abs_sum products<=norm ->
  Z.abs (mma_tf32_seed_scale*seed_units-ideal)<=tc_budget params (count*R) norm ->
  exists final_units,floating_finite_units Binary32 final=Some final_units /\
  Z.abs (mma_tf32_seed_scale*final_units-(ideal+mma_tf32_sum products))<=tc_budget params ((count+List.length pairs)*R) norm.
Proof.
  intros chain limit Within native pairs seed final Conforming Chain.
  induction Chain as [seed|lhs rhs rest seed middle final Native Chain IH];
    intros Lengths products count ideal norm seed_units Products Seed Hnorm Hlimit Hcount Hsum Prior.
  - cbn in Products;inversion Products;subst;exists seed_units;split;[exact Seed|].
    cbn;rewrite Nat.add_0_r,Z.add_0_r;exact Prior.
  - inversion Lengths as [|pair others Length Lengths'];subst;cbn [fst] in Length.
    rewrite mma_tf32_chain_products_cons in Products.
    destruct (mma_tf32_products lhs rhs) as [here|] eqn:Here;[|discriminate].
    destruct (mma_tf32_chain_products rest) as [later|] eqn:Later;[|discriminate].
    inversion Products;subst products;clear Products.
    rewrite mma_tf32_abs_sum_app in Hsum.
    pose proof (mma_tf32_abs_sum_nonnegative here);pose proof (mma_tf32_abs_sum_nonnegative later).
    cbn [List.length] in Hcount.
    destruct (tc_chain_step_guard chain limit Within lhs rhs seed here count ideal norm seed_units Length Here Seed Hnorm Hlimit
      ltac:(lia) ltac:(lia) Prior) as [Decode [Guard M]].
    set (input:={|mma_tf32_left:=lhs;mma_tf32_right:=rhs;mma_tf32_accumulator:=seed|}) in *.
    set (previous:=tc_budget params (count*R) norm) in *.
    destruct (Conforming input middle Guard Native) as [decoded [middle_units [Decoded [Valid [Middle Error]]]]].
    change (decode_mma_tf32_dot params input=Some decoded) in Decoded.
    rewrite Decode in Decoded;injection Decoded as <-.
    assert (Error2:Z.abs (mma_tf32_seed_scale*middle_units-(mma_tf32_seed_scale*seed_units+mma_tf32_sum here))<=
      mma_tf32_error params (Z.abs (mma_tf32_seed_scale*seed_units)+mma_tf32_abs_sum here))
      by exact Error.
    clear Error;rename Error2 into Error.
    assert (Step:Z.abs (mma_tf32_seed_scale*middle_units-(ideal+mma_tf32_sum here))<=
      previous+tc_budget params R (norm+previous)).
    { replace (mma_tf32_seed_scale*middle_units-(ideal+mma_tf32_sum here)) with
        ((mma_tf32_seed_scale*middle_units-(mma_tf32_seed_scale*seed_units+mma_tf32_sum here))+
         (mma_tf32_seed_scale*seed_units-ideal)) by ring.
      pose proof (Z.abs_triangle (mma_tf32_seed_scale*middle_units-(mma_tf32_seed_scale*seed_units+mma_tf32_sum here))
        (mma_tf32_seed_scale*seed_units-ideal));lia. }
    assert (Chunks:tc_budget params (S count*R) norm=previous+tc_budget params R (norm+previous)).
    { unfold tc_budget,previous;rewrite Nat.mul_succ_l;apply accumulation_error_budget_chunks. }
    rewrite <-Chunks in Step.
    assert (Next:Z.abs (ideal+mma_tf32_sum here)+mma_tf32_abs_sum later<=norm).
    { pose proof (mma_tf32_sum_within here);pose proof (Z.abs_triangle ideal (mma_tf32_sum here));lia. }
    destruct (IH Lengths' later (S count) (ideal+mma_tf32_sum here) norm middle_units eq_refl Middle Hnorm Hlimit
      ltac:(lia) Next Step) as [final_units [Final Bound]].
    exists final_units;split;[exact Final|].
    rewrite mma_tf32_sum_app;replace (ideal+(mma_tf32_sum here+mma_tf32_sum later)) with
      (ideal+mma_tf32_sum here+mma_tf32_sum later) by ring.
    replace (count+List.length ((lhs,rhs)::rest))%nat with (S count+List.length rest)%nat by (cbn;lia);exact Bound.
Qed.

Lemma native_pairs_chain_exists_general_within_at : forall (chain:nat) (limit:Z),tc_headroom_within_at params chain limit ->
  forall native pairs,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  Forall (fun pair=>List.length (fst pair)=8%nat) pairs ->
  forall products count ideal norm seed seed_units,
  mma_tf32_chain_products pairs=Some products ->
  floating_finite_units Binary32 seed=Some seed_units ->
  0<=norm -> norm<=limit -> (count+List.length pairs<=chain)%nat ->
  Z.abs ideal+mma_tf32_abs_sum products<=norm ->
  Z.abs (mma_tf32_seed_scale*seed_units-ideal)<=tc_budget params (count*R) norm ->
  exists final,native_pairs_chain native pairs seed final.
Proof.
  intros chain limit Within native pairs Conforming Responds Lengths.
  induction pairs as [|[lhs rhs] rest IH];intros products count ideal norm seed seed_units Products Seed Hnorm Hlimit Hcount Hsum Prior.
  - exists seed;constructor.
  - inversion Lengths as [|pair others Length Lengths'];subst;cbn [fst] in Length.
    rewrite mma_tf32_chain_products_cons in Products.
    destruct (mma_tf32_products lhs rhs) as [here|] eqn:Here;[|discriminate].
    destruct (mma_tf32_chain_products rest) as [later|] eqn:Later;[|discriminate].
    inversion Products;subst products;clear Products.
    rewrite mma_tf32_abs_sum_app in Hsum.
    pose proof (mma_tf32_abs_sum_nonnegative here);pose proof (mma_tf32_abs_sum_nonnegative later).
    cbn [List.length] in Hcount.
    destruct (tc_chain_step_guard chain limit Within lhs rhs seed here count ideal norm seed_units Length Here Seed Hnorm Hlimit
      ltac:(lia) ltac:(lia) Prior) as [Decode [Guard M]].
    set (input:={|mma_tf32_left:=lhs;mma_tf32_right:=rhs;mma_tf32_accumulator:=seed|}) in *.
    set (previous:=tc_budget params (count*R) norm) in *.
    destruct (Responds input (mma_tf32_guard_responds _ _ Guard)) as [middle Native].
    destruct (Conforming input middle Guard Native) as [decoded [middle_units [Decoded [Valid [Middle Error]]]]].
    change (decode_mma_tf32_dot params input=Some decoded) in Decoded.
    rewrite Decode in Decoded;injection Decoded as <-.
    assert (Error2:Z.abs (mma_tf32_seed_scale*middle_units-(mma_tf32_seed_scale*seed_units+mma_tf32_sum here))<=
      mma_tf32_error params (Z.abs (mma_tf32_seed_scale*seed_units)+mma_tf32_abs_sum here))
      by exact Error.
    clear Error;rename Error2 into Error.
    assert (Step:Z.abs (mma_tf32_seed_scale*middle_units-(ideal+mma_tf32_sum here))<=
      previous+tc_budget params R (norm+previous)).
    { replace (mma_tf32_seed_scale*middle_units-(ideal+mma_tf32_sum here)) with
        ((mma_tf32_seed_scale*middle_units-(mma_tf32_seed_scale*seed_units+mma_tf32_sum here))+
         (mma_tf32_seed_scale*seed_units-ideal)) by ring.
      pose proof (Z.abs_triangle (mma_tf32_seed_scale*middle_units-(mma_tf32_seed_scale*seed_units+mma_tf32_sum here))
        (mma_tf32_seed_scale*seed_units-ideal));lia. }
    assert (Chunks:tc_budget params (S count*R) norm=previous+tc_budget params R (norm+previous)).
    { unfold tc_budget,previous;rewrite Nat.mul_succ_l;apply accumulation_error_budget_chunks. }
    rewrite <-Chunks in Step.
    assert (Next:Z.abs (ideal+mma_tf32_sum here)+mma_tf32_abs_sum later<=norm).
    { pose proof (mma_tf32_sum_within here);pose proof (Z.abs_triangle ideal (mma_tf32_sum here));lia. }
    destruct (IH Lengths' later (S count) (ideal+mma_tf32_sum here) norm middle middle_units eq_refl Middle Hnorm Hlimit
      ltac:(lia) Next Step) as [final Chain].
    exists final;econstructor;[exact Native|exact Chain].
Qed.

(** The chain theorems under any limit pair with headroom (#444). *)
Theorem native_pairs_chain_error_within_at : forall chain limit,tc_headroom_within_at params chain limit ->
  forall native pairs final products,
  mma_tf32_numerical_conformance params native ->
  native_pairs_chain native pairs 0 final ->
  Forall (fun pair=>List.length (fst pair)=8%nat) pairs ->
  mma_tf32_chain_products pairs=Some products ->
  (List.length pairs<=chain)%nat -> mma_tf32_abs_sum products<=limit ->
  exists final_units,floating_finite_units Binary32 final=Some final_units /\
  Z.abs (mma_tf32_seed_scale*final_units-mma_tf32_sum products)<=
    tc_budget params (List.length pairs*R) (mma_tf32_abs_sum products).
Proof.
  intros chain limit Within native pairs final products Conforming Chain Lengths Products Count Limit.
  pose proof (mma_tf32_abs_sum_nonnegative products).
  destruct (native_pairs_chain_general_within_at chain limit Within native pairs 0 final Conforming Chain Lengths products 0 0
    (mma_tf32_abs_sum products) 0 Products eq_refl ltac:(lia) Limit ltac:(lia) ltac:(cbn;lia)
    ltac:(cbn;pose proof (tc_budget_nonnegative 0 (mma_tf32_abs_sum products) H);lia)) as [final_units [Final Bound]].
  exists final_units;split;[exact Final|];cbn in Bound;exact Bound.
Qed.
Theorem native_pairs_chain_exists_within_at : forall chain limit,tc_headroom_within_at params chain limit ->
  forall native pairs products,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  Forall (fun pair=>List.length (fst pair)=8%nat) pairs ->
  mma_tf32_chain_products pairs=Some products ->
  (List.length pairs<=chain)%nat -> mma_tf32_abs_sum products<=limit ->
  exists final,native_pairs_chain native pairs 0 final.
Proof.
  intros chain limit Within native pairs products Conforming Responds Lengths Products Count Limit.
  pose proof (mma_tf32_abs_sum_nonnegative products).
  exact (native_pairs_chain_exists_general_within_at chain limit Within native pairs Conforming Responds Lengths products 0 0
    (mma_tf32_abs_sum products) 0 0 Products eq_refl ltac:(lia) Limit ltac:(lia) ltac:(cbn;lia)
    ltac:(cbn;pose proof (tc_budget_nonnegative 0 (mma_tf32_abs_sum products) H);lia)).
Qed.
End Profile.

(** The default limits of an admissible profile. *)
Theorem native_pairs_chain_error_at : forall params,tc_profile_admissible params ->
  forall native pairs final products,
  mma_tf32_numerical_conformance params native ->
  native_pairs_chain native pairs 0 final ->
  Forall (fun pair=>List.length (fst pair)=8%nat) pairs ->
  mma_tf32_chain_products pairs=Some products ->
  (List.length pairs<=tc_chain_limit)%nat -> mma_tf32_abs_sum products<=tc_norm_limit ->
  exists final_units,floating_finite_units Binary32 final=Some final_units /\
  Z.abs (mma_tf32_seed_scale*final_units-mma_tf32_sum products)<=
    tc_budget params (List.length pairs*mma_tf32_rounding_allowances params) (mma_tf32_abs_sum products).
Proof. intros params [Inner Within];exact (native_pairs_chain_error_within_at params Inner _ _ Within). Qed.
Theorem native_pairs_chain_exists_at : forall params,tc_profile_admissible params ->
  forall native pairs products,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  Forall (fun pair=>List.length (fst pair)=8%nat) pairs ->
  mma_tf32_chain_products pairs=Some products ->
  (List.length pairs<=tc_chain_limit)%nat -> mma_tf32_abs_sum products<=tc_norm_limit ->
  exists final,native_pairs_chain native pairs 0 final.
Proof. intros params [Inner Within];exact (native_pairs_chain_exists_within_at params Inner _ _ Within). Qed.

(** ** A100 instances: the former statements, unchanged *)
Definition mma_tf32_native_responds (native:mma_tf32_dot->Z->Prop) :=
  mma_tf32_native_responds_at a100_mma_tf32_envelope_parameters native.

Lemma native_pairs_chain_general_within : forall (chain:nat) (limit:Z),tc_headroom_within chain limit -> forall native pairs seed final,
  a100_mma_tf32_numerical_conformance native ->
  native_pairs_chain native pairs seed final ->
  Forall (fun pair=>List.length (fst pair)=8%nat) pairs ->
  forall products count ideal norm seed_units,
  mma_tf32_chain_products pairs=Some products ->
  floating_finite_units Binary32 seed=Some seed_units ->
  0<=norm -> norm<=limit -> (count+List.length pairs<=chain)%nat ->
  Z.abs ideal+mma_tf32_abs_sum products<=norm ->
  Z.abs (mma_tf32_seed_scale*seed_units-ideal)<=tc_a100_budget (count*10) norm ->
  exists final_units,floating_finite_units Binary32 final=Some final_units /\
  Z.abs (mma_tf32_seed_scale*final_units-(ideal+mma_tf32_sum products))<=tc_a100_budget ((count+List.length pairs)*10) norm.
Proof. exact (native_pairs_chain_general_within_at a100_mma_tf32_envelope_parameters eq_refl). Qed.
Lemma native_pairs_chain_general : forall native pairs seed final,
  a100_mma_tf32_numerical_conformance native ->
  native_pairs_chain native pairs seed final ->
  Forall (fun pair=>List.length (fst pair)=8%nat) pairs ->
  forall products count ideal norm seed_units,
  mma_tf32_chain_products pairs=Some products ->
  floating_finite_units Binary32 seed=Some seed_units ->
  0<=norm -> norm<=tc_norm_limit -> (count+List.length pairs<=tc_chain_limit)%nat ->
  Z.abs ideal+mma_tf32_abs_sum products<=norm ->
  Z.abs (mma_tf32_seed_scale*seed_units-ideal)<=tc_a100_budget (count*10) norm ->
  exists final_units,floating_finite_units Binary32 final=Some final_units /\
  Z.abs (mma_tf32_seed_scale*final_units-(ideal+mma_tf32_sum products))<=tc_a100_budget ((count+List.length pairs)*10) norm.
Proof. exact (native_pairs_chain_general_within tc_chain_limit tc_norm_limit tc_headroom_default). Qed.

(** A chain from [+0]: the result is finite and within [10*length] allowances
    of the exact sum of all products. *)
Theorem native_pairs_chain_error : forall native pairs final products,
  a100_mma_tf32_numerical_conformance native ->
  native_pairs_chain native pairs 0 final ->
  Forall (fun pair=>List.length (fst pair)=8%nat) pairs ->
  mma_tf32_chain_products pairs=Some products ->
  (List.length pairs<=tc_chain_limit)%nat -> mma_tf32_abs_sum products<=tc_norm_limit ->
  exists final_units,floating_finite_units Binary32 final=Some final_units /\
  Z.abs (mma_tf32_seed_scale*final_units-mma_tf32_sum products)<=
    tc_a100_budget (List.length pairs*10) (mma_tf32_abs_sum products).
Proof. exact (native_pairs_chain_error_at a100_mma_tf32_envelope_parameters a100_tc_profile_admissible). Qed.

(** Existence of a chain: the instruction responds to every accepted input,
    and every input of an accepted chain is inside the guard. *)
Lemma native_pairs_chain_exists_general_within : forall (chain:nat) (limit:Z),tc_headroom_within chain limit -> forall native pairs,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  Forall (fun pair=>List.length (fst pair)=8%nat) pairs ->
  forall products count ideal norm seed seed_units,
  mma_tf32_chain_products pairs=Some products ->
  floating_finite_units Binary32 seed=Some seed_units ->
  0<=norm -> norm<=limit -> (count+List.length pairs<=chain)%nat ->
  Z.abs ideal+mma_tf32_abs_sum products<=norm ->
  Z.abs (mma_tf32_seed_scale*seed_units-ideal)<=tc_a100_budget (count*10) norm ->
  exists final,native_pairs_chain native pairs seed final.
Proof. exact (native_pairs_chain_exists_general_within_at a100_mma_tf32_envelope_parameters eq_refl). Qed.
Lemma native_pairs_chain_exists_general : forall native pairs,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  Forall (fun pair=>List.length (fst pair)=8%nat) pairs ->
  forall products count ideal norm seed seed_units,
  mma_tf32_chain_products pairs=Some products ->
  floating_finite_units Binary32 seed=Some seed_units ->
  0<=norm -> norm<=tc_norm_limit -> (count+List.length pairs<=tc_chain_limit)%nat ->
  Z.abs ideal+mma_tf32_abs_sum products<=norm ->
  Z.abs (mma_tf32_seed_scale*seed_units-ideal)<=tc_a100_budget (count*10) norm ->
  exists final,native_pairs_chain native pairs seed final.
Proof. exact (native_pairs_chain_exists_general_within tc_chain_limit tc_norm_limit tc_headroom_default). Qed.
Theorem native_pairs_chain_exists : forall native pairs products,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  Forall (fun pair=>List.length (fst pair)=8%nat) pairs ->
  mma_tf32_chain_products pairs=Some products ->
  (List.length pairs<=tc_chain_limit)%nat -> mma_tf32_abs_sum products<=tc_norm_limit ->
  exists final,native_pairs_chain native pairs 0 final.
Proof. exact (native_pairs_chain_exists_at a100_mma_tf32_envelope_parameters a100_tc_profile_admissible). Qed.

(** The chain theorems under any limit pair with headroom (#444). *)
Theorem native_pairs_chain_error_within : forall chain limit,tc_headroom_within chain limit ->
  forall native pairs final products,
  a100_mma_tf32_numerical_conformance native ->
  native_pairs_chain native pairs 0 final ->
  Forall (fun pair=>List.length (fst pair)=8%nat) pairs ->
  mma_tf32_chain_products pairs=Some products ->
  (List.length pairs<=chain)%nat -> mma_tf32_abs_sum products<=limit ->
  exists final_units,floating_finite_units Binary32 final=Some final_units /\
  Z.abs (mma_tf32_seed_scale*final_units-mma_tf32_sum products)<=
    tc_a100_budget (List.length pairs*10) (mma_tf32_abs_sum products).
Proof. exact (native_pairs_chain_error_within_at a100_mma_tf32_envelope_parameters eq_refl). Qed.
Theorem native_pairs_chain_exists_within : forall chain limit,tc_headroom_within chain limit ->
  forall native pairs products,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  Forall (fun pair=>List.length (fst pair)=8%nat) pairs ->
  mma_tf32_chain_products pairs=Some products ->
  (List.length pairs<=chain)%nat -> mma_tf32_abs_sum products<=limit ->
  exists final,native_pairs_chain native pairs 0 final.
Proof. exact (native_pairs_chain_exists_within_at a100_mma_tf32_envelope_parameters eq_refl). Qed.

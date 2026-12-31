(** Finite source check and local certificate for [loop.interchange].
    Accepts carry-free perfect nests whose bounds and constant positive steps
    come from admission facts, whose body may contain nested [ForInstruction]
    (void or carried), [IfInstruction], [DimInstruction], and [CastInstruction],
    and whose accesses pass [nested_footprint_check] under the stage's input
    contract (supporting outer loop-invariant linear bases, inner bounded-loop
    spans, and cross-iteration disjoint multi-store footprints). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence MemoryTotality FiniteMemory KernelArguments LaunchContext.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.StructuredEquality memory.RankOneAccess
  reindex.IterationPermutation reindex.InterchangeNest reindex.InterchangeJoint
  reindex.EquivReplacement reindex.NestedInterchangeFootprint.
From Kcert.Forms.loop_tile_ordered Require Import Eligibility.
From Kcert.Forms.loop_reindex Require Import CoalesceChecked InterchangeChecked.
Import ListNotations.
Open Scope list_scope.
Open Scope Z_scope.

Definition nested_index_seed (facts : admission_facts) (pair : nat * admission_fact) : na_facts :=
  match tile_index_fact facts (fst pair) with
  | Some (lower, upper) =>
    if upper =? lower + 1 then [(fst pair, na_literal lower)]
    else if (0 <=? lower) && (lower <? upper) then [(fst pair, na_base_var (fst pair))]
    else []
  | None => []
  end.

Definition nested_loop_seed (lower : nat) (lo_min lo_end step_val : Z) (is_row : bool) : nested_affine_index :=
  if lo_end =? lo_min + 1 then
    {| na_bases := [];
       na_row := if is_row then step_val else 0;
       na_col := if is_row then 0 else step_val;
       na_const := lo_min;
       na_span := 0 |}
  else
    {| na_bases := [(lower, 1)];
       na_row := if is_row then step_val else 0;
       na_col := if is_row then 0 else step_val;
       na_const := 0;
       na_span := 0 |}.

Definition nested_affine_seeds (facts : admission_facts)
    (outer inner lower inner_lower : nat)
    (lo1_min lo1_end s1 lo2_min lo2_end s2 : Z) : na_facts :=
  (outer, nested_loop_seed lower lo1_min lo1_end s1 true) ::
  (inner, nested_loop_seed inner_lower lo2_min lo2_end s2 false) ::
  flat_map (nested_index_seed facts) facts.

Definition loop_interchange_source_check iw parameters schema facts instruction : bool :=
  match coalesce_source_parts instruction with
  | Some (lower, upper, step, outer, inner_lower, inner_upper, inner_step, inner, body) =>
    match tile_index_fact facts lower, tile_index_fact facts upper, tile_index_fact facts step,
          tile_index_fact facts inner_lower, tile_index_fact facts inner_upper, tile_index_fact facts inner_step with
    | Some (lo1_min, lo1_end), Some (rows_lower, rows_end), Some (s1_lo, s1_end),
      Some (lo2_min, lo2_end), Some (width_lower, width_end), Some (s2_lo, s2_end) =>
      (s1_end =? s1_lo + 1) && (0 <? s1_lo) && (s1_lo <? scalar_half iw Index) &&
      (s2_end =? s2_lo + 1) && (0 <? s2_lo) && (s2_lo <? scalar_half iw Index) &&
      (0 <=? lo1_min) && (lo1_end <=? scalar_half iw Index) &&
      (0 <=? lo2_min) && (lo2_end <=? scalar_half iw Index) &&
      (0 <=? rows_lower) && (rows_end - 1 + s1_lo <=? scalar_half iw Index) &&
      (0 <=? width_lower) && (width_end - 1 + s2_lo <=? scalar_half iw Index) &&
      nat_nodupb (map fst parameters) &&
      let RI := (Z.max 0 (rows_end - 1 - lo1_min) + s1_lo - 1) / s1_lo - 1 in
      let JI := (Z.max 0 (width_end - 1 - lo2_min) + s2_lo - 1) / s2_lo - 1 in
      let afacts := nested_affine_seeds facts outer inner lower inner_lower lo1_min lo1_end s1_lo lo2_min lo2_end s2_lo in
      match nested_region_accesses parameters facts RI JI (scalar_half iw Index) afacts body with
      | Some accesses => nested_footprint_check facts schema RI JI (scalar_half iw Index) accesses
      | None => false
      end
    | _, _, _, _, _, _ => false
    end
  | None => false
  end.

Lemma admission_facts_index_bounds_ok : forall iw cfg ctx base facts env,
  admission_environment_models iw cfg ctx base facts env ->
  facts_index_bounds_ok facts env.
Proof.
  intros iw cfg ctx base facts env Models id lo hi Lookup.
  specialize (Models id); rewrite Lookup in Models.
  destruct Models as [binding [Binding [bits [-> [_ Range]]]]]; exists bits; auto.
Qed.

Lemma nested_seeds_model :
  forall iw cfg ctx base facts env outer inner lower inner_lower
    lo1 lo1_min lo1_end hi1 s1 lo2 lo2_min lo2_end hi2 s2 i j,
    admission_environment_models iw cfg ctx base facts env ->
    env lower = Some (ScalarBinding (Bits Index lo1)) ->
    env inner_lower = Some (ScalarBinding (Bits Index lo2)) ->
    lo1_min <= lo1 < lo1_end ->
    lo2_min <= lo2 < lo2_end ->
    0 <= lo1 -> 0 <= lo2 -> 0 < s1 -> 0 < s2 ->
    hi1 < scalar_half iw Index -> hi2 < scalar_half iw Index ->
    interchange_guard env outer inner (strided_trip_count lo1 hi1 s1) (strided_trip_count lo2 hi2 s2) (i, j) = true ->
    na_env_models iw env (Z.of_nat i) (Z.of_nat j)
      (nested_affine_seeds facts outer inner lower inner_lower lo1_min lo1_end s1 lo2_min lo2_end s2)
      (nested_interchange_env env outer inner lo1 s1 lo2 s2 (i, j)).
Proof.
  intros iw cfg ctx base facts env outer inner lower inner_lower
    lo1 lo1_min lo1_end hi1 s1 lo2 lo2_min lo2_end hi2 s2 i j
    Models Elo1 Elo2 Rlo1 Rlo2 Lo1nn Lo2nn S1pos S2pos Hi1lt Hi2lt Guard.
  apply interchange_guard_spec in Guard; destruct Guard as [Ilt [Jlt [Distinct [OuterFresh InnerFresh]]]].
  pose proof (index_half_modulus iw) as Half.
  pose proof (strided_trip_count_index_lt lo1 hi1 s1 i S1pos Ilt) as RowLt.
  pose proof (strided_trip_count_index_lt lo2 hi2 s2 j S2pos Jlt) as ColLt.
  intros x e Member; destruct Member as [Pair | [Pair | Member]].
  - injection Pair as <- <-; exists 0; unfold nested_loop_seed; unfold nested_interchange_env; cbn [fst snd].
    destruct (Nat.eqb_spec outer inner) as [Same | _]; [contradiction | rewrite Nat.eqb_refl].
    destruct (Z.eqb_spec lo1_end (lo1_min + 1)) as [Exact | _]; cbn [na_span].
    + split; [lia|].
      assert (lo1 = lo1_min) by lia; subst lo1.
      replace (na_value env _ (Z.of_nat i) (Z.of_nat j) + 0) with (lo1_min + Z.of_nat i * s1)
        by (unfold na_value; cbn; ring).
      unfold make_bits; rewrite normalize_bits_small by nia; reflexivity.
    + split; [lia|].
      replace (na_value env _ (Z.of_nat i) (Z.of_nat j) + 0) with (lo1 + Z.of_nat i * s1)
        by (unfold na_value; cbn [na_bases na_row na_col na_const na_bases_value]; unfold na_var_value; rewrite Elo1; ring).
      unfold make_bits; rewrite normalize_bits_small by nia; reflexivity.
  - injection Pair as <- <-; exists 0; unfold nested_loop_seed; unfold nested_interchange_env; cbn [fst snd].
    rewrite Nat.eqb_refl.
    destruct (Z.eqb_spec lo2_end (lo2_min + 1)) as [Exact | _]; cbn [na_span].
    + split; [lia|].
      assert (lo2 = lo2_min) by lia; subst lo2.
      replace (na_value env _ (Z.of_nat i) (Z.of_nat j) + 0) with (lo2_min + Z.of_nat j * s2)
        by (unfold na_value; cbn; ring).
      unfold make_bits; rewrite normalize_bits_small by nia; reflexivity.
    + split; [lia|].
      replace (na_value env _ (Z.of_nat i) (Z.of_nat j) + 0) with (lo2 + Z.of_nat j * s2)
        by (unfold na_value; cbn [na_bases na_row na_col na_const na_bases_value]; unfold na_var_value; rewrite Elo2; ring).
      unfold make_bits; rewrite normalize_bits_small by nia; reflexivity.
  - apply in_flat_map in Member as [[key fact] [_ Seed]].
    unfold nested_index_seed in Seed; cbn [fst] in Seed.
    destruct (tile_index_fact facts key) as [[lo hi]|] eqn:Fact; [|contradiction].
    destruct (tile_index_fact_models _ _ _ _ _ _ _ _ _ Fact Models) as [bits [Binding [Valid Range]]].
    unfold nested_interchange_env.
    destruct (Z.eqb_spec hi (lo + 1)) as [Exact | _].
    + destruct Seed as [Pair | []]; injection Pair as <- <-; exists 0; cbn [na_span na_literal]; split; [lia|].
      assert (bits = lo) by lia; subst bits.
      destruct (Nat.eqb_spec key inner) as [-> | _]; [congruence|].
      destruct (Nat.eqb_spec key outer) as [-> | _]; [congruence|].
      rewrite Binding.
      replace (na_value env (na_literal lo) (Z.of_nat i) (Z.of_nat j) + 0) with lo
        by (unfold na_value, na_literal; cbn; ring).
      unfold make_bits; rewrite normalize_bits_small; [reflexivity | unfold value_well_formed in Valid; lia].
    + destruct ((0 <=? lo) && (lo <? hi)) eqn:PosRange; [|contradiction].
      destruct Seed as [Pair | []]; injection Pair as <- <-; exists 0; cbn [na_span na_base_var]; split; [lia|].
      destruct (Nat.eqb_spec key inner) as [-> | _]; [congruence|].
      destruct (Nat.eqb_spec key outer) as [-> | _]; [congruence|].
      rewrite Binding.
      replace (na_value env (na_base_var key) (Z.of_nat i) (Z.of_nat j) + 0) with bits
        by (unfold na_value, na_base_var; cbn [na_bases na_row na_col na_const na_bases_value]; unfold na_var_value; rewrite Binding; ring).
      unfold make_bits; rewrite normalize_bits_small; [reflexivity | unfold value_well_formed in Valid; lia].
Qed.

Theorem checked_loop_interchange_joint :
  forall iw parameters schema facts source candidate,
    loop_interchange_source_check iw parameters schema facts source = true ->
    interchange_runtime_instruction source = Some candidate ->
    forall cfg context base env memory first_fuel second_fuel local final other last,
      check_execution_context iw context = Returned tt ->
      admission_environment_models iw cfg (execution_access_context context) base facts env ->
      contract_environment iw parameters schema cfg env ->
      eval_instruction_in_context iw cfg context first_fuel (eval_region_in_context first_fuel iw cfg context) source env memory = Returned (local, final) ->
      eval_instruction_in_context iw cfg context second_fuel (eval_region_in_context second_fuel iw cfg context) candidate env memory = Returned (other, last) ->
      local = other /\ byte_memory_equiv final last.
Proof.
  intros iw parameters schema facts source candidate Check Decoded cfg context base env memory
    first_fuel second_fuel local final other last Context Models
    [values [entries [arguments [Contract [Attach Preserve]]]]] Source Target.
  unfold loop_interchange_source_check in Check.
  destruct (coalesce_source_parts source) as [[[[[[[[[lower upper] step] outer] inner_lower] inner_upper] inner_step] inner] body]|] eqn:Parts; [|discriminate].
  destruct (tile_index_fact facts lower) as [[lo1_min lo1_end]|] eqn:Lo1Fact; [|discriminate].
  destruct (tile_index_fact facts upper) as [[rows_lower rows_end]|] eqn:RowsFact; [|discriminate].
  destruct (tile_index_fact facts step) as [[s1_lo s1_end]|] eqn:S1Fact; [|discriminate].
  destruct (tile_index_fact facts inner_lower) as [[lo2_min lo2_end]|] eqn:Lo2Fact; [|discriminate].
  destruct (tile_index_fact facts inner_upper) as [[width_lower width_end]|] eqn:WidthFact; [|discriminate].
  destruct (tile_index_fact facts inner_step) as [[s2_lo s2_end]|] eqn:S2Fact; [|discriminate].
  set (RI := (Z.max 0 (rows_end - 1 - lo1_min) + s1_lo - 1) / s1_lo - 1) in Check.
  set (JI := (Z.max 0 (width_end - 1 - lo2_min) + s2_lo - 1) / s2_lo - 1) in Check.
  set (afacts := nested_affine_seeds facts outer inner lower inner_lower lo1_min lo1_end s1_lo lo2_min lo2_end s2_lo) in Check.
  destruct (nested_region_accesses parameters facts RI JI (scalar_half iw Index) afacts body) as [accesses|] eqn:Walk;
    [|rewrite !andb_false_r in Check; discriminate].
  repeat rewrite andb_true_iff in Check.
  destruct Check as [[[[[[[[[[[[[[[S1Eq S1Pos] S1Half] S2Eq] S2Pos] S2Half] Lo1Min] Lo1End] Lo2Min] Lo2End] RowsLo] RowsEnd] WidthLo] WidthEnd] Ids] Footprint].
  apply Z.eqb_eq in S1Eq, S2Eq; apply Z.ltb_lt in S1Pos, S1Half, S2Pos, S2Half;
    apply Z.leb_le in Lo1Min, Lo1End, Lo2Min, Lo2End, RowsLo, RowsEnd, WidthLo, WidthEnd.
  rewrite (coalesce_source_parts_sound _ _ _ _ _ _ _ _ _ _ Parts) in Decoded, Source.
  cbn in Decoded; injection Decoded as <-.
  destruct (tile_index_fact_models _ _ _ _ _ _ _ _ _ Lo1Fact Models) as [lo1 [Lo1Bind [_ Lo1Range]]].
  destruct (tile_index_fact_models _ _ _ _ _ _ _ _ _ RowsFact Models) as [hi1 [Hi1Bind [_ Hi1Range]]].
  destruct (tile_index_fact_models _ _ _ _ _ _ _ _ _ S1Fact Models) as [s1 [S1Bind [_ S1Range]]].
  destruct (tile_index_fact_models _ _ _ _ _ _ _ _ _ Lo2Fact Models) as [lo2 [Lo2Bind [_ Lo2Range]]].
  destruct (tile_index_fact_models _ _ _ _ _ _ _ _ _ WidthFact Models) as [hi2 [Hi2Bind [_ Hi2Range]]].
  destruct (tile_index_fact_models _ _ _ _ _ _ _ _ _ S2Fact Models) as [s2 [S2Bind [_ S2Range]]].
  assert (Es1 : s1 = s1_lo) by lia; subst s1.
  assert (Es2 : s2 = s2_lo) by lia; subst s2.
  pose proof (admission_facts_index_bounds_ok _ _ _ _ _ _ Models) as BaseOk.
  pose proof (attached_parameters_bound parameters values arguments env (nat_nodupb_sound _ Ids) Attach Preserve) as Bound.
  assert (N1Bound : Z.of_nat (strided_trip_count lo1 hi1 s1_lo) <= RI + 1).
  { unfold RI; replace ((Z.max 0 (rows_end - 1 - lo1_min) + s1_lo - 1) / s1_lo - 1 + 1)
      with ((Z.max 0 (rows_end - 1 - lo1_min) + s1_lo - 1) / s1_lo) by ring.
    apply strided_trip_count_upper_bound; lia. }
  assert (N2Bound : Z.of_nat (strided_trip_count lo2 hi2 s2_lo) <= JI + 1).
  { unfold JI; replace ((Z.max 0 (width_end - 1 - lo2_min) + s2_lo - 1) / s2_lo - 1 + 1)
      with ((Z.max 0 (width_end - 1 - lo2_min) + s2_lo - 1) / s2_lo) by ring.
    apply strided_trip_count_upper_bound; lia. }
  assert (Seeds : forall p,
    interchange_guard env outer inner (strided_trip_count lo1 hi1 s1_lo) (strided_trip_count lo2 hi2 s2_lo) p = true ->
    na_env_models iw env (Z.of_nat (fst p)) (Z.of_nat (snd p)) afacts
      (nested_interchange_env env outer inner lo1 s1_lo lo2 s2_lo p)).
  { intros [i j] Guard; cbn [fst snd].
    exact (nested_seeds_model iw cfg _ base facts env outer inner lower inner_lower
      lo1 lo1_min lo1_end hi1 s1_lo lo2 lo2_min lo2_end hi2 s2_lo i j
      Models Lo1Bind Lo2Bind Lo1Range Lo2Range ltac:(lia) ltac:(lia) S1Pos S2Pos ltac:(lia) ltac:(lia) Guard). }
  pose proof (nested_interchange_footprint_law iw cfg parameters schema values entries Contract
    facts env RI JI accesses BaseOk Footprint context body outer inner lo1 s1_lo lo2 s2_lo
    (strided_trip_count lo1 hi1 s1_lo) (strided_trip_count lo2 hi2 s2_lo) afacts
    Bound Seeds Walk N1Bound N2Bound) as Law.
  pose proof (nested_iterations_independent iw cfg parameters schema values entries Contract
    facts env RI JI accesses Footprint
    (strided_trip_count lo1 hi1 s1_lo) (strided_trip_count lo2 hi2 s2_lo) N1Bound N2Bound) as Independent.
  exact (nested_interchange_instruction_joint iw cfg context first_fuel second_fuel
    lower upper step outer inner_lower inner_upper inner_step inner body env memory
    lo1 hi1 s1_lo lo2 hi2 s2_lo _ _ local final other last Context
    Lo1Bind Hi1Bind S1Bind Lo2Bind Hi2Bind S2Bind
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    Law Independent Source Target).
Qed.

Definition loop_interchange_local_checker iw parameters schema facts source candidate :
  option (equiv_instruction_rewrite iw (fun _ => True) parameters schema facts source candidate).
Proof.
  destruct (loop_interchange_source_check iw parameters schema facts source) eqn:Check; [|exact None].
  destruct (interchange_runtime_instruction source) as [expected|] eqn:Decoded; [|exact None].
  destruct (structured_instruction_eq_dec expected candidate) as [Equal | Different]; [|exact None]; subst expected.
  refine (Some {| equiv_instruction_joint := _ |}).
  intros cfg context base env memory first_fuel second_fuel local final other last _ Context Models Caller _ First Second.
  exact (checked_loop_interchange_joint iw parameters schema facts source candidate Check Decoded
    cfg context base env memory first_fuel second_fuel local final other last Context Models Caller First Second).
Defined.

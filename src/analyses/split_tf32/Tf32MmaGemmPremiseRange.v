(** * The single-pass TF32 GEMM under the input-range precondition: range, guard discharge, outputs and progress
    (tf32-input-precondition).
    A caller whose A and B words are finite with [|x| < 2^54] (the v2 contract value premise
    with power [tm_premise_power]) satisfies the machine guard on every tile, so the guarded
    machine (spec/machine/Tf32MmaGemm.v) and the guard-free machine
    (spec/machine/Tf32MmaGemmUnguarded.v) have the same tile values, steps and runs
    ([tm_run_discharged]). Every rounded operand is then at most [2^54] ([2^203] units), so a
    chain of up to [tm_free_kact_limit = 2^16] K positions has a norm of at most
    [tmf_norm_limit = 2^16 * 2^406] units of [2^-298]; at that limit the sequential source
    chain and the [ceil(kact/8)] chained instructions keep their running bounds inside the
    FP32 range ([tmf_mma_headroom] here, [Tf32MmaGemmPremised.tmf_source_headroom]). The per-output and progress
    proofs are those of Tf32MmaGemmOutput.v and Tf32MmaGemmRuns.v at these limits; the numerical relation is in
    analyses/numerics/Tf32MmaGemmPremised.v. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome FloatingBits FloatingValue FloatingCompute FloatingNumericalBudget AccumulationBudget
 RuntimeBinding RuntimeMemory.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm SplitTf32Gemm Tf32MmaGemm Tf32MmaGemmUnguarded.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Spec.problem Require Import InputContract ValuePremise.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaTerms Tf32MmaChain Tf32MmaOperands Tf32MmaOutput Tf32MmaRuns
 Tf32SourceValues.
From Kcert.Analyses.tf32conv Require Import Tf32ConvRuns Tf32ConvDischarge.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry GemmSourceIteration.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output SplitTf32Runs Tf32MmaGemmOutput Tf32MmaGemmOrder Tf32MmaGemmRuns.
Import ListNotations.
Open Scope Z_scope.

(** ** The input range *)
Definition tm_premise_power : Z := 54.
(** Magnitude bits of [2^54]: [181 * 2^23]. *)
Definition tmf_magnitude_limit : Z := 1518338048.

Lemma value_premise_wordb_mono : forall p q raw,p<=q -> value_premise_wordb p raw=true -> value_premise_wordb q raw=true.
Proof.
  unfold value_premise_wordb;intros p q raw Le Word.
  destruct (floating_finite_units Binary32 raw);[|discriminate].
  apply Z.ltb_lt in Word;apply Z.ltb_lt.
  assert (2^(p+149)<=2^(q+149)) by (apply Z.pow_le_mono_r;lia);lia.
Qed.

(** A word in range is a valid binary32 word whose magnitude bits are below [181 * 2^23]. *)
Lemma tmf_word_fields : forall raw,value_premise_wordb tm_premise_power raw=true ->
  floating_raw_valid Binary32 raw /\ raw mod 2^31<tmf_magnitude_limit.
Proof.
  intros raw Word;unfold value_premise_wordb,tm_premise_power in Word.
  destruct (floating_finite_units Binary32 raw) as [units|] eqn:Units;[|discriminate].
  apply Z.ltb_lt in Word.
  destruct (binary32_finite_units_fields _ _ Units) as [Valid [_ Abs]].
  split;[unfold floating_raw_valid;cbn;exact Valid|].
  rewrite binary32_magnitude_fields;unfold tmf_magnitude_limit.
  pose proof (Z.mod_pos_bound raw (2^23) ltac:(lia)) as Fraction.
  pose proof (Z.mod_pos_bound (raw/2^23) (2^8) ltac:(lia)) as Exponent.
  set (e:=(raw/2^23) mod 2^8) in *;set (m:=raw mod 2^23) in *.
  destruct (e =? 0) eqn:Zero;[apply Z.eqb_eq in Zero;rewrite Zero;lia|].
  assert (Small:e<=180).
  { destruct (Z.le_gt_cases e 180) as [Le|Gt];[exact Le|exfalso].
    assert (2^180<=2^(e-1)) by (apply Z.pow_le_mono_r;lia).
    assert (2^23*2^180<=(2^23+m)*2^(e-1)) by (apply Z.mul_le_mono_nonneg;lia).
    change (2^23*2^180) with (2^203) in *;change (54+149) with 203 in Word;lia. }
  change (2^23) with 8388608 in *;lia.
Qed.
Lemma tmf_word_small : forall raw,value_premise_wordb tm_premise_power raw=true -> tc_smallb raw=true.
Proof. intros raw Word;apply (value_premise_small tm_premise_power);[unfold tm_premise_power;lia|exact Word]. Qed.

(** The rounded word keeps magnitude bits of at most [181 * 2^23] (it reaches [2^54] at most). *)
Lemma tmf_rounded_magnitude : forall raw,value_premise_wordb tm_premise_power raw=true ->
  (tf32_rna_word raw) mod 2^31<=tmf_magnitude_limit.
Proof.
  intros raw Word;destruct (tmf_word_fields raw Word) as [Valid Small].
  pose proof (tc_small_not_nan raw Valid (tmf_word_small raw Word)) as Clear.
  rewrite tf32_rna_word_non_nan by assumption.
  unfold tmf_magnitude_limit in *.
  unfold floating_raw_valid in Valid;cbn in Valid;change (2^31) with 2147483648 in *.
  pose proof (Z.div_mod raw 2147483648 ltac:(lia));pose proof (Z.mod_pos_bound raw 2147483648 ltac:(lia)).
  assert (raw/2147483648<2) by (apply Z.div_lt_upper_bound;lia).
  assert (0<=raw/2147483648) by (apply Z.div_pos;lia).
  set (sgn:=raw/2147483648) in *;set (m:=raw mod 2147483648) in *.
  pose proof (Z.mod_pos_bound (m+4096) 8192 ltac:(lia)).
  pose proof (Z.div_mod (m+4096) 8192 ltac:(lia)).
  assert (0<=(m+4096)/8192) by (apply Z.div_pos;lia).
  assert ((m+4096)/8192<185345) by (apply Z.div_lt_upper_bound;lia).
  replace (raw+4096) with ((m+4096)+sgn*262144*8192) by lia.
  rewrite Z.mod_add by lia.
  replace (m+4096+sgn*262144*8192-(m+4096) mod 8192) with ((m+4096-(m+4096) mod 8192)+sgn*2147483648) by lia.
  rewrite Z.mod_add,Z.mod_small by lia;lia.
Qed.

(** A word in range rounds to a guarded finite TF32 word of at most [2^203] units. *)
Theorem tmf_rna_operand : forall raw,value_premise_wordb tm_premise_power raw=true ->
  floating_raw_valid Binary32 raw /\ tc_smallb (tf32_rna_word raw)=true /\
  floating_finiteb (tf32_rna_word raw)=true /\ Z.abs (tc_units (tf32_rna_word raw))<=2^203.
Proof.
  intros raw Word;destruct (tmf_word_fields raw Word) as [Valid _].
  pose proof (tmf_rounded_magnitude raw Word) as Magnitude.
  assert (Small:tc_smallb (tf32_rna_word raw)=true).
  { unfold tc_smallb,tc_limit;rewrite tf32_land_magnitude;apply Z.ltb_lt;unfold tmf_magnitude_limit in Magnitude;lia. }
  destruct (tm_rna_finite raw Valid Small) as [Operand _].
  split;[exact Valid|split;[exact Small|split;[exact Operand|]]].
  pose proof (tf32_rna_word_valid raw Valid) as RoundedValid.
  set (r:=tf32_rna_word raw) in *.
  pose proof (tf32_magnitude_fields r RoundedValid) as Fields.
  pose proof (floating_unpack_valid Binary32 r) as [Ex Fx].
  change (floating_fraction_capacity Binary32) with 8388608 in Fx.
  change (floating_exponent_capacity Binary32) with 256 in Ex.
  set (e:=floating_exponent (floating_unpack Binary32 r)) in *.
  set (f:=floating_fraction (floating_unpack Binary32 r)) in *.
  unfold tmf_magnitude_limit in Magnitude.
  assert (Exponent:e<=181) by lia.
  assert (Top:e=181 -> f=0) by lia.
  assert (Finite:floating_finite_units Binary32 r=Some (if floating_sign (floating_unpack Binary32 r)
    then -(if e=?0 then f else (8388608+f)*2^(e-1)) else (if e=?0 then f else (8388608+f)*2^(e-1)))).
  { rewrite (floating_finite_units_ieee Binary32 eq_refl),(proj2 (floating_raw_validb_spec Binary32 r) RoundedValid).
    change (floating_exponent_capacity Binary32-1) with 255;fold e f.
    destruct (Z.eqb_spec e 255);[lia|reflexivity]. }
  rewrite (sg_units_of _ _ Finite).
  assert (Mag:0<=(if e=?0 then f else (8388608+f)*2^(e-1))<=2^203).
  { destruct (Z.eqb_spec e 0);[lia|].
    destruct (Z.eq_dec e 181) as [E|E].
    + rewrite E,(Top E);vm_compute;split;congruence.
    + assert (P:2^(e-1)<=2^179) by (apply Z.pow_le_mono_r;lia).
      assert (0<2^(e-1)) by (apply Z.pow_pos_nonneg;lia).
      change (2^203) with (16777216*2^179);nia. }
  destruct (floating_sign (floating_unpack Binary32 r));lia.
Qed.

(** Every word of a view in range: a covered argument (power at most 54) loads words in range,
    and an element that does not load reads as [+0]. *)
Definition tm_words_in_range (words:nat->Z) := forall i,value_premise_wordb tm_premise_power (words i)=true.
Definition tm_premise_coversb (premises:list value_premise) position :=
  existsb (fun premise=>Nat.eqb (premise_argument premise) position && (premise_magnitude_power premise<=?tm_premise_power)%Z)
    premises.
Theorem tm_premise_words_in_range : forall cfg context memory values premises position view,
  value_premises_valid Index64 cfg (execution_access_context context) memory values premises ->
  tm_premise_coversb premises position=true -> argument_view values position=Some view ->
  tm_words_in_range (tc_view_words cfg context memory view).
Proof.
  intros cfg context memory values premises position view Valid Covers View i.
  unfold tm_premise_coversb in Covers;apply existsb_exists in Covers as [premise [Member Matches]].
  apply Bool.andb_true_iff in Matches as [Same Power];apply Nat.eqb_eq in Same;apply Z.leb_le in Power.
  unfold value_premises_valid in Valid;rewrite Forall_forall in Valid.
  destruct (Valid premise Member) as [other [Other Words]].
  rewrite Same,View in Other;injection Other as <-.
  unfold tc_view_words;rewrite tc_load_word_premise.
  destruct (premise_word _ _ _ _ _ _) as [raw|] eqn:Word;[|reflexivity].
  exact (value_premise_wordb_mono _ _ _ Power (Words _ _ Word)).
Qed.

Theorem tm_premise_words_normal : forall cfg context memory values premises position view,
  normal_premises_valid Index64 cfg (execution_access_context context) memory values (premises_normal premises) ->
  tm_premise_coversb premises position=true -> argument_view values position=Some view ->
  tc_words_normal (tc_view_words cfg context memory view).
Proof.
  intros cfg context memory values premises position view Valid Covers View i.
  unfold tm_premise_coversb in Covers;apply existsb_exists in Covers as [premise [Member Matches]].
  apply Bool.andb_true_iff in Matches as [Same _];apply Nat.eqb_eq in Same.
  unfold normal_premises_valid in Valid;rewrite Forall_forall in Valid.
  destruct (Valid {|normal_premise_argument:=premise_argument premise|}
    ltac:(apply in_map_iff;exists premise;split;[reflexivity|exact Member])) as [other [Other Words]].
  cbn [normal_premise_argument] in Other;rewrite Same,View in Other;injection Other as <-.
  unfold tc_view_words;rewrite tc_load_word_premise.
  destruct (premise_word _ _ _ _ _ _) as [raw|] eqn:Word;[|reflexivity].
  exact (Words _ _ Word).
Qed.

(** ** Discharge of the guard *)
Theorem tm_guard_discharged : forall s t A B kact tile,tm_words_in_range A -> tm_words_in_range B ->
  tc_words_normal A -> tc_words_normal B -> tm_guardb s t A B kact tile=true.
Proof.
  intros s t A B kact tile Ar Br An Bn;unfold tm_guardb;apply Bool.andb_true_iff;split;
    apply forallb_forall;intros;apply forallb_forall;intros;unfold tc_okb;apply Bool.andb_true_iff;split.
  - exact (proj1 (proj2 (tmf_rna_operand _ (Ar _)))).
  - exact (tc_raw_normal_rounded _ (proj1 (tmf_rna_operand _ (Ar _))) (An _)).
  - exact (proj1 (proj2 (tmf_rna_operand _ (Br _)))).
  - exact (tc_raw_normal_rounded _ (proj1 (tmf_rna_operand _ (Br _))) (Bn _)).
Qed.

Section Discharged.
Variables (native:mma_tf32_dot->Z->Prop) (s:gt_shape) (t:gt_tile) (A B:nat->Z) (rows kact grid:nat).
Hypotheses (Ar:tm_words_in_range A) (Br:tm_words_in_range B) (An:tc_words_normal A) (Bn:tc_words_normal B).

Theorem tm_tile_values_discharged : forall tile value,
  tm_tile_values native s t A B rows kact tile value <-> tm_tile_values_native native s t A B rows kact tile value.
Proof.
  intros tile value;unfold tm_tile_values,tm_tile_values_native;rewrite (tm_guard_discharged s t A B kact tile Ar Br An Bn).
  split;intros Values rho gam Rho Gam Owned;specialize (Values rho gam Rho Gam Owned);
    destruct (tm_keepb s t tile rho gam);exact Values.
Qed.
Theorem tm_step_discharged : forall action state next,
  tm_step native s t A B rows kact grid action state next <-> tm_step_native native s t A B rows kact grid action state next.
Proof.
  intros action state next;split;intros Step;destruct Step as [bid state value Bid slot tile Tile Values].
  - apply TmNativeStep;[exact Bid|exact Tile|apply tm_tile_values_discharged;exact Values].
  - apply TmStep;[exact Bid|exact Tile|apply tm_tile_values_discharged;exact Values].
Qed.
Theorem tm_run_discharged : forall actions state final,
  tm_run native s t A B rows kact grid actions state final <-> tm_run_native native s t A B rows kact grid actions state final.
Proof.
  intros actions;induction actions as [|action rest IH];intros state final;split;intros Run;inversion Run;subst.
  - apply TmNativeRunDone.
  - apply TmRunDone.
  - eapply TmNativeRunStep;[apply tm_step_discharged;eassumption|apply IH;eassumption].
  - eapply TmRunStep;[apply tm_step_discharged;eassumption|apply IH;eassumption].
Qed.
End Discharged.

(** ** Chain limits under the input range *)
Definition tmf_chain_limit : nat := (tm_free_kact_limit/8)%nat.
Definition tmf_norm_limit : Z := Z.of_nat tm_free_kact_limit*2^406.
Lemma tmf_steps_bound : forall kact,(kact<=tm_free_kact_limit)%nat ->
  (kact<=8*tm_steps kact)%nat /\ (tm_steps kact<=tmf_chain_limit)%nat.
Proof.
  intros kact Limit;unfold tm_steps,tmf_chain_limit in *.
  pose proof (Nat.div_mod (kact+7) 8 ltac:(lia));pose proof (Nat.mod_upper_bound (kact+7) 8 ltac:(lia)).
  split;[lia|];assert (Steps:((kact+7)/8<=(tm_free_kact_limit+7)/8)%nat) by (apply Nat.div_le_mono;lia).
  change ((tm_free_kact_limit+7)/8)%nat with 8192%nat in Steps;change (tm_free_kact_limit/8)%nat with 8192%nat;lia.
Qed.
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].
Lemma tmf_mma_headroom : tc_headroom_within tmf_chain_limit tmf_norm_limit.
Proof. split;[vm_compute;discriminate|vm_compute;discriminate]. Qed.
(** A TF32 m16n8k8 profile the premised chains accept: eight products per output and headroom at the limits. *)
Definition tmf_profile_admissible params :=
  mma_tf32_inner_dimension params=8%nat /\ tc_headroom_within_at params tmf_chain_limit tmf_norm_limit.
Theorem a100_tmf_profile_admissible : tmf_profile_admissible a100_mma_tf32_envelope_parameters.
Proof. split;[reflexivity|exact (proj1 (tc_headroom_within_profile _ _) tmf_mma_headroom)]. Qed.

Lemma tmf_norm_bound : forall s A B kact r c,tm_words_in_range A -> tm_words_in_range B ->
  (kact<=tm_free_kact_limit)%nat -> tm_norm s A B kact r c<=tmf_norm_limit.
Proof.
  intros s A B kact r c Ar Br Limit;unfold tm_norm.
  assert (Each:zsum kact (fun k=>Z.abs (tm_term s A B r c k))<=zsum kact (fun _=>2^406)).
  { apply zsum_le;intros k K;unfold tm_term,tm_src_a,tm_src_b;rewrite Z.abs_mul;change (2^406) with (2^203*2^203).
    destruct (tmf_rna_operand _ (Ar (gt_a_index s r k))) as [_ [_ [_ Ba]]].
    destruct (tmf_rna_operand _ (Br (gt_b_index s r k c))) as [_ [_ [_ Bb]]].
    apply Z.mul_le_mono_nonneg;lia. }
  assert (Const:forall m,zsum m (fun _=>2^406)=Z.of_nat m*2^406) by (induction m;[reflexivity|rewrite zsum_succ,IHm;lia]).
  rewrite Const in Each;unfold tmf_norm_limit.
  assert (Z.of_nat kact*2^406<=Z.of_nat tm_free_kact_limit*2^406) by (apply Z.mul_le_mono_nonneg_r;lia).
  lia.
Qed.
Lemma tm_words_in_range_valid : forall words,tm_words_in_range words -> tc_words_valid words.
Proof. intros words W i;exact (proj1 (tmf_rna_operand _ (W i))). Qed.

Section OutputFree.
Variable s:gt_shape.
Variable t:gt_tile.
Variables A B:nat->Z.
Variables kact tile rho gam:nat.
Hypothesis ShapeValid:tm_shape_validb s=true.
Hypothesis TileValid:sg_tile_validb s t=true.
Hypothesis AValid:tc_words_valid A.
Hypothesis BValid:tc_words_valid B.
Hypothesis ANormal:tc_words_normal A.
Hypothesis BNormal:tc_words_normal B.
Hypothesis Guard:tm_guardb s t A B kact tile=true.
Hypothesis Rho:(rho<gt_bm t)%nat.
Hypothesis Gam:(gam<gt_bn t)%nat.
Hypothesis Limit:(kact<=tm_free_kact_limit)%nat.
Hypothesis Ar:tm_words_in_range A.
Hypothesis Br:tm_words_in_range B.
Let r:=(gt_row_base s t tile+rho)%nat.
Let c:=(gt_col_base s t tile+gam)%nat.

Lemma tmf_geometry : gt_geometry s t.
Proof using TileValid. exact (sg_geometry_of s t TileValid). Qed.

Lemma tmf_guard_a : forall k,(k<kact)%nat -> tc_smallb (tf32_rna_word (A (gt_a_index s r k)))=true.
Proof.
  intros k K;unfold tm_guardb in Guard;apply Bool.andb_true_iff in Guard as [Ga _].
  rewrite forallb_forall in Ga;specialize (Ga rho ltac:(apply in_seq;lia)).
  rewrite forallb_forall in Ga;pose proof (Ga k ltac:(apply in_seq;lia)) as Ok;apply Bool.andb_true_iff in Ok;tauto.
Qed.
Lemma tmf_guard_b : forall k,(k<kact)%nat -> tc_smallb (tf32_rna_word (B (gt_b_index s r k c)))=true.
Proof.
  intros k K;unfold tm_guardb in Guard;apply Bool.andb_true_iff in Guard as [_ Gb].
  rewrite forallb_forall in Gb;specialize (Gb gam ltac:(apply in_seq;lia)).
  rewrite forallb_forall in Gb;unfold r,c;rewrite (gt_row_base_batch s t tmf_geometry tile rho k _ Rho).
  pose proof (Gb k ltac:(apply in_seq;lia)) as Ok;apply Bool.andb_true_iff in Ok;tauto.
Qed.
Lemma tmf_a_raw_value : forall k,(k<kact)%nat -> sg_a_raw s t A kact tile rho k=A (gt_a_index s r k).
Proof. intros k K;unfold sg_a_raw;apply Nat.ltb_lt in K;rewrite K;reflexivity. Qed.
Lemma tmf_b_raw_value : forall k,(k<kact)%nat -> sg_b_raw s t B kact tile gam k=B (gt_b_index s r k c).
Proof.
  intros k K;unfold sg_b_raw;apply Nat.ltb_lt in K;rewrite K.
  unfold r,c;rewrite (gt_row_base_batch s t tmf_geometry tile rho k _ Rho);reflexivity.
Qed.

(** The product of the declared term at K position [k]. *)
Definition tmf_pair_term (k:nat) :=
  tc_units (tf32_rna_word (sg_a_raw s t A kact tile rho k))*tc_units (tf32_rna_word (sg_b_raw s t B kact tile gam k)).
Lemma tmf_pair_operands : forall k,
  mma_tf32_operandb (tf32_rna_word (sg_a_raw s t A kact tile rho k))=true /\
  mma_tf32_operandb (tf32_rna_word (sg_b_raw s t B kact tile gam k))=true.
Proof.
  intros k;destruct (Nat.ltb_spec k kact) as [K|K].
  - rewrite tmf_a_raw_value,tmf_b_raw_value by exact K.
    destruct (tm_rna_operand _ (AValid _) (tmf_guard_a k K) (ANormal _)) as [Oa _].
    destruct (tm_rna_operand _ (BValid _) (tmf_guard_b k K) (BNormal _)) as [Ob _].
    split;assumption.
  - unfold sg_a_raw,sg_b_raw;apply Nat.ltb_ge in K;rewrite K.
    destruct tm_zero_operand as [O _];split;exact O.
Qed.
Lemma tmf_pair_zero : forall k,(kact<=k)%nat -> tmf_pair_term k=0.
Proof.
  intros k K;unfold tmf_pair_term,sg_a_raw,sg_b_raw;apply Nat.ltb_ge in K;rewrite K.
  destruct tm_zero_operand as [_ Z0];rewrite Z0;reflexivity.
Qed.
Lemma tmf_pair_source : forall k,(k<kact)%nat -> tmf_pair_term k=tm_term s A B r c k.
Proof.
  intros k K;unfold tmf_pair_term,tm_term,tm_src_a,tm_src_b;rewrite tmf_a_raw_value,tmf_b_raw_value by exact K;reflexivity.
Qed.

Lemma tmf_pair_products : forall st,
  mma_tf32_products (tm_left_words s t A kact tile rho st) (tm_right_words s t B kact tile gam st)=
  Some (map (fun cc=>tmf_pair_term (8*st+cc)) (seq 0 8)).
Proof.
  intros st;unfold tm_left_words,tm_right_words.
  rewrite (tc_products_map (fun cc=>tf32_rna_word (sg_a_raw s t A kact tile rho (8*st+cc)))
    (fun cc=>tf32_rna_word (sg_b_raw s t B kact tile gam (8*st+cc)))).
  - reflexivity.
  - intros cc _;apply tmf_pair_operands.
Qed.

Definition tmf_pair st := (tm_left_words s t A kact tile rho st,tm_right_words s t B kact tile gam st).
Lemma tmf_chain_products_steps : forall count,
  mma_tf32_chain_products (map tmf_pair (seq 0 count))=
  Some (concat (map (fun st=>map (fun cc=>tmf_pair_term (8*st+cc)) (seq 0 8)) (seq 0 count))).
Proof.
  intros count;induction count;[reflexivity|].
  rewrite seq_S,!map_app,concat_app.
  apply mma_tf32_chain_products_app;[exact IHcount|].
  cbn [map];unfold tmf_pair;rewrite mma_tf32_chain_products_cons;rewrite tmf_pair_products;cbn [mma_tf32_chain_products concat];rewrite ?app_nil_r;reflexivity.
Qed.

Definition tmf_step_terms :=
  concat (map (fun st=>map (fun cc=>tmf_pair_term (8*st+cc)) (seq 0 8)) (seq 0 (tm_steps kact))).

(** Instruction [st] reads K positions [8*st .. 8*st+7]; positions from [kact] on are zero. *)
Lemma tmf_regroup : forall (f:nat->Z),
  (forall k,(kact<=k)%nat -> f k=0) ->
  zsum (tm_steps kact) (fun st=>zsum 8 (fun cc=>f (8*st+cc)%nat))=zsum kact f.
Proof.
  intros f Zero;destruct (tmf_steps_bound kact Limit) as [Pad _].
  set (S0:=tm_steps kact) in *.
  transitivity (zsum (S0*8) f).
  { rewrite zsum_mul;apply zsum_ext;intros st _;apply zsum_ext;intros cc _;f_equal;lia. }
  replace (S0*8)%nat with (kact+(S0*8-kact))%nat by lia.
  rewrite zsum_add,(zsum_ext (S0*8-kact) _ (fun _=>0)),zsum_zero,Z.add_0_r;[reflexivity|].
  intros i _;apply Zero;lia.
Qed.

Lemma tmf_sum_identity : mma_tf32_sum tmf_step_terms=tm_ideal s A B kact r c.
Proof.
  unfold tmf_step_terms;rewrite mma_tf32_sum_concat.
  rewrite (zsum_ext _ _ (fun st=>zsum 8 (fun cc=>tmf_pair_term (8*st+cc)))) by
    (intros st _;apply mma_tf32_sum_map).
  rewrite (tmf_regroup tmf_pair_term tmf_pair_zero).
  unfold tm_ideal;apply zsum_ext;intros k K;apply tmf_pair_source,K.
Qed.
Lemma tmf_abs_identity : mma_tf32_abs_sum tmf_step_terms=tm_norm s A B kact r c.
Proof.
  unfold tmf_step_terms;rewrite mma_tf32_abs_sum_concat.
  rewrite (zsum_ext _ _ (fun st=>zsum 8 (fun cc=>Z.abs (tmf_pair_term (8*st+cc))))) by
    (intros st _;apply mma_tf32_abs_sum_map).
  rewrite (tmf_regroup (fun k=>Z.abs (tmf_pair_term k)) (fun k K=>f_equal Z.abs (tmf_pair_zero k K))).
  unfold tm_norm;apply zsum_ext;intros k K;rewrite tmf_pair_source by exact K;reflexivity.
Qed.

Lemma tmf_native_chain_pairs : forall native sts seed final,
  tm_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8) sts seed final ->
  native_pairs_chain native (map tmf_pair sts) seed final.
Proof.
  intros native sts seed final Chain;induction Chain;cbn;[constructor|].
  econstructor;[|exact IHChain].
  rewrite (tm_step_input_exact s t A B kact tile (16*(rho/16)) (8*(gam/8)) st seed (rho mod 16) (gam mod 8)
    ltac:(apply Nat.mod_upper_bound;lia) ltac:(apply Nat.mod_upper_bound;lia)) in H.
  replace (16*(rho/16)+rho mod 16)%nat with rho in H by (pose proof (Nat.div_mod rho 16 ltac:(lia));lia).
  replace (8*(gam/8)+gam mod 8)%nat with gam in H by (pose proof (Nat.div_mod gam 8 ltac:(lia));lia).
  exact H.
Qed.
Lemma tmf_pairs_native_chain : forall native sts seed final,
  native_pairs_chain native (map tmf_pair sts) seed final ->
  tm_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8) sts seed final.
Proof.
  intros native sts;induction sts as [|st rest IH];intros seed final Chain;cbn in Chain;inversion Chain;subst.
  - constructor.
  - econstructor;[|apply IH;eassumption].
    rewrite (tm_step_input_exact s t A B kact tile (16*(rho/16)) (8*(gam/8)) st seed (rho mod 16) (gam mod 8)
      ltac:(apply Nat.mod_upper_bound;lia) ltac:(apply Nat.mod_upper_bound;lia)).
    replace (16*(rho/16)+rho mod 16)%nat with rho by (pose proof (Nat.div_mod rho 16 ltac:(lia));lia).
    replace (8*(gam/8)+gam mod 8)%nat with gam by (pose proof (Nat.div_mod gam 8 ltac:(lia));lia).
    eassumption.
Qed.
Lemma tmf_pair_lengths : forall sts,Forall (fun pair=>List.length (fst pair)=8%nat) (map tmf_pair sts).
Proof.
  intros sts;apply Forall_forall;intros pair Member;apply in_map_iff in Member as [st [<- _]].
  cbn [fst tmf_pair];unfold tm_left_words;rewrite length_map,length_seq;reflexivity.
Qed.

Lemma tmf_source_small : forall k,(k<kact)%nat ->
  tc_smallb (tf32_rna_word (A (gt_a_index s r k)))=true /\ tc_smallb (tf32_rna_word (B (gt_b_index s r k c)))=true.
Proof using ShapeValid TileValid AValid BValid Guard Rho Gam Limit Ar Br.
  intros k K;split;[apply tmf_guard_a|apply tmf_guard_b];exact K.
Qed.

(** Main per-output theorem. *)
Theorem tmf_output_error_at : forall params,tmf_profile_admissible params -> forall native value,
  mma_tf32_numerical_conformance params native ->
  tm_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8)
    (seq 0 (tm_steps kact)) 0 value ->
  exists units,floating_finite_units Binary32 value=Some units /\
  Z.abs (mma_tf32_seed_scale*units-tm_ideal s A B kact r c)<=
    tc_budget params (tm_steps kact*mma_tf32_rounding_allowances params) (tm_norm s A B kact r c).
Proof using ShapeValid TileValid AValid BValid ANormal BNormal Guard Rho Gam Limit Ar Br.
  intros params [Inner Within] native value Conforming Chain.
  pose proof (tmf_native_chain_pairs native _ 0 value Chain) as Pairs.
  pose proof (tmf_chain_products_steps (tm_steps kact)) as Products;fold tmf_step_terms in Products.
  assert (Count:(List.length (map tmf_pair (seq 0 (tm_steps kact)))<=tmf_chain_limit)%nat).
  { rewrite length_map,length_seq;destruct (tmf_steps_bound kact Limit);lia. }
  assert (Norm:mma_tf32_abs_sum tmf_step_terms<=tmf_norm_limit).
  { rewrite tmf_abs_identity.
    exact (tmf_norm_bound s A B kact r c Ar Br Limit). }
  destruct (native_pairs_chain_error_within_at params Inner _ _ Within native _ value tmf_step_terms Conforming Pairs (tmf_pair_lengths _) Products Count Norm)
    as [units [Units Bound]].
  rewrite length_map,length_seq,tmf_sum_identity,tmf_abs_identity in Bound.
  exists units;split;[exact Units|exact Bound].
Qed.
Theorem tmf_output_error : forall native value,
  a100_mma_tf32_numerical_conformance native ->
  tm_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8)
    (seq 0 (tm_steps kact)) 0 value ->
  exists units,floating_finite_units Binary32 value=Some units /\
  Z.abs (mma_tf32_seed_scale*units-tm_ideal s A B kact r c)<=
    tc_a100_budget (tm_steps kact*10) (tm_norm s A B kact r c).
Proof. exact (tmf_output_error_at _ a100_tmf_profile_admissible). Qed.
Theorem tmf_output_exists_at : forall params,tmf_profile_admissible params -> forall native,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  exists value,tm_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8)
    (seq 0 (tm_steps kact)) 0 value.
Proof using ShapeValid TileValid AValid BValid ANormal BNormal Guard Rho Gam Limit Ar Br.
  intros params [Inner Within] native Conforming Responds.
  pose proof (tmf_chain_products_steps (tm_steps kact)) as Products;fold tmf_step_terms in Products.
  assert (Count:(List.length (map tmf_pair (seq 0 (tm_steps kact)))<=tmf_chain_limit)%nat).
  { rewrite length_map,length_seq;destruct (tmf_steps_bound kact Limit);lia. }
  assert (Norm:mma_tf32_abs_sum tmf_step_terms<=tmf_norm_limit).
  { rewrite tmf_abs_identity.
    exact (tmf_norm_bound s A B kact r c Ar Br Limit). }
  destruct (native_pairs_chain_exists_within_at params Inner _ _ Within native _ tmf_step_terms Conforming Responds (tmf_pair_lengths _) Products Count Norm)
    as [value Chain].
  exists value;apply tmf_pairs_native_chain;exact Chain.
Qed.
End OutputFree.
(** ** Progress under the device premises and the input range *)
Section RunsFree.
Variable native:mma_tf32_dot->Z->Prop.
Variable s:gt_shape.
Variable t:gt_tile.
Variables A B:nat->Z.
Variables rows kact grid:nat.
Hypothesis ShapeValid:tm_shape_validb s=true.
Hypothesis TileValid:sg_tile_validb s t=true.
Hypothesis RowsCap:(rows<=gt_rows_cap s)%nat.
Hypothesis GridPositive:(0<grid)%nat.
Variable params:mma_tf32_parameters.
Hypothesis Admissible:tmf_profile_admissible params.
Hypothesis Conforming:mma_tf32_numerical_conformance params native.
Hypothesis Responds:mma_tf32_native_responds_at params native.
Hypothesis Ar:tm_words_in_range A.
Hypothesis Br:tm_words_in_range B.
Hypothesis ANormal:tc_words_normal A.
Hypothesis BNormal:tc_words_normal B.
Hypothesis Limit:(kact<=tm_free_kact_limit)%nat.
Open Scope nat_scope.

Theorem tmf_values_exist : forall tile,exists V,tm_tile_values native s t A B rows kact tile V.
Proof using native s t A B rows kact grid ShapeValid TileValid params Admissible Conforming Responds Ar Br ANormal BNormal Limit.
  intros tile;unfold tm_tile_values;rewrite (tm_guard_discharged s t A B kact tile Ar Br ANormal BNormal).
  destruct (tc_finite_choice (fun rho gam v=>
    tm_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8)
      (seq 0 (tm_steps kact)) 0%Z v) (gt_bm t) (gt_bn t)) as [V HV].
  - intros rho gam Rho Gam.
    exact (tmf_output_exists_at s t A B kact tile rho gam ShapeValid TileValid (tm_words_in_range_valid A Ar)
      (tm_words_in_range_valid B Br) ANormal BNormal (tm_guard_discharged s t A B kact tile Ar Br ANormal BNormal) Rho Gam Limit Ar Br
      params Admissible native Conforming Responds).
  - exists (fun rho gam=>if tm_keepb s t tile rho gam then V rho gam else 0%Z).
    intros rho gam Rho Gam _;destruct (tm_keepb s t tile rho gam);[apply HV;assumption|reflexivity].
Qed.

Lemma tmf_count_tile : forall bid c,bid<grid -> c<sg_block_count s t rows grid bid -> tc_block_tile grid bid c<sg_tiles s t rows.
Proof using GridPositive Limit RowsCap grid kact rows s t.
  intros bid c Bd C;unfold sg_block_count,tc_block_tile in *.
  destruct (Nat.ltb_spec bid (sg_tiles s t rows)) as [T|T];[|lia].
  assert (c*grid<=sg_tiles s t rows-bid+grid-1-grid).
  { assert (c+1<=(sg_tiles s t rows-bid+grid-1)/grid) by lia.
    assert ((c+1)*grid<=(sg_tiles s t rows-bid+grid-1)/grid*grid) by (apply Nat.mul_le_mono_r;lia).
    pose proof (Nat.div_mod (sg_tiles s t rows-bid+grid-1) grid ltac:(lia)).
    pose proof (Nat.mod_upper_bound (sg_tiles s t rows-bid+grid-1) grid ltac:(lia));nia. }
  lia.
Qed.
Theorem tmf_maximal_finished : forall state,tm_run_inv native s t A B rows kact grid state ->
  (forall action next,~tm_step native s t A B rows kact grid action state next) -> sg_finished s t rows grid state.
Proof using native s t A B rows kact grid ShapeValid TileValid RowsCap GridPositive params Admissible Conforming Responds Ar Br ANormal BNormal Limit.
  intros state Inv Stuck bid Bd.
  destruct (Nat.eq_dec (sg_progress state bid) (sg_block_count s t rows grid bid)) as [E|Ne];[exact E|exfalso].
  pose proof (tmi_bound _ _ _ _ _ _ _ _ _ Inv bid Bd) as Bound.
  assert (Less:sg_progress state bid<sg_block_count s t rows grid bid) by lia.
  destruct (tmf_values_exist (tm_order_tile s t rows (tc_block_tile grid bid (sg_progress state bid)))) as [V Values].
  apply (Stuck bid _ (TmStep native s t A B rows kact grid bid state V Bd (tmf_count_tile bid _ Bd Less) Values)).
Qed.

Definition tmf_work state := tg_nsum grid (fun bid=>sg_block_count s t rows grid bid-sg_progress state bid).
Lemma tmf_step_work : forall action state next,tm_run_inv native s t A B rows kact grid state ->
  tm_step native s t A B rows kact grid action state next -> tmf_work next<tmf_work state.
Proof using A B GridPositive Limit RowsCap TileValid grid kact native rows s t.
  intros action state next Inv Step;destruct Step as [bid state V Bd slot tile Tile Values];unfold tmf_work;cbn [sg_progress].
  pose proof (tm_block_count_bound native s t A B rows kact grid TileValid RowsCap GridPositive bid _ Bd Tile) as CB.
  apply (tg_nsum_lt grid _ _ bid);[|exact Bd|].
  - intros bid' B';unfold sg_set_progress;destruct (Nat.eqb_spec bid' bid) as [->|N1];lia.
  - unfold sg_set_progress;rewrite Nat.eqb_refl;lia.
Qed.
Theorem tmf_finished_run_exists : forall state,tm_run_inv native s t A B rows kact grid state ->
  exists actions final,tm_run native s t A B rows kact grid actions state final /\ sg_finished s t rows grid final.
Proof using native s t A B rows kact grid ShapeValid TileValid RowsCap GridPositive params Admissible Conforming Responds Ar Br ANormal BNormal Limit.
  intros state Inv.
  remember (tmf_work state) as k eqn:Work;revert state Inv Work.
  induction k as [k IH] using (well_founded_induction lt_wf);intros state Inv Work.
  destruct (tc_all_or_open (fun bid _=>sg_progress state bid=sg_block_count s t rows grid bid) grid 1
    (fun bid _=>Nat.eq_dec _ _)) as [All|[bid [z [Bd [Z Open]]]]].
  - exists [],state;split;[constructor|intros bid Bd;exact (All bid 0 Bd ltac:(lia))].
  - pose proof (tmi_bound _ _ _ _ _ _ _ _ _ Inv bid Bd) as Bound.
    assert (Less:sg_progress state bid<sg_block_count s t rows grid bid) by lia.
    destruct (tmf_values_exist (tm_order_tile s t rows (tc_block_tile grid bid (sg_progress state bid)))) as [V Values].
    pose proof (TmStep native s t A B rows kact grid bid state V Bd (tmf_count_tile bid _ Bd Less) Values) as Step.
    set (next:={|sg_progress:=sg_set_progress (sg_progress state) bid (S (sg_progress state bid));
      sg_log:=rev (sg_tile_outputs s t rows (tm_order_tile s t rows (tc_block_tile grid bid (sg_progress state bid))) V)++sg_log state|}) in Step.
    destruct (IH (tmf_work next) ltac:(rewrite Work;exact (tmf_step_work _ _ _ Inv Step)) next
      (tm_step_inv native s t A B rows kact grid TileValid RowsCap GridPositive _ _ _ Inv Step) eq_refl) as [actions [final [Run Finished]]].
    exists (bid::actions),final;split;[econstructor;[exact Step|exact Run]|exact Finished].
Qed.
End RunsFree.

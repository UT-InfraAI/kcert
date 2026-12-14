(** One guarded output of the single-pass TF32 GEMM machine (spec/machine/Tf32MmaGemm.v).

    - The single-TF32 chain [gt_chain] of output [(r, c)] is the sequential
      FP32 FMA chain over the [kact] TF32 terms [rna a_k * rna b_k]
      (k ascending) ([tm_chain_terms]); analyses/numerics/Tf32MmaGemmNumerics.v
      bounds it.
    - Machine side: the PTX fragment layout delivers to every scalar output,
      for instruction [st], the eight K positions [8*st ..] of its own A row
      and B column; positions from [kact] on are zero words and contribute
      exact zero products. Under the device premise the [ceil(kact/8)] chained
      instructions return a finite word within the per-instruction allowances
      of the same exact sum.

    The proofs follow SplitTf32Output.v with one part per K position. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm SplitTf32Gemm Tf32MmaGemm.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaTerms Tf32MmaChain Tf32MmaOperands Tf32MmaOutput.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry GemmSourceIteration.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output.
Import ListNotations.
Open Scope Z_scope.

(** ** The source chain as a chain of TF32 terms *)
Definition tm_src_a s (A:nat->Z) r k := tf32_rna_word (A (gt_a_index s r k)).
Definition tm_src_b s (B:nat->Z) r c k := tf32_rna_word (B (gt_b_index s r k c)).
Definition tm_term s A B r c k := tc_units (tm_src_a s A r k)*tc_units (tm_src_b s B r c k).
(** The exact sum of the declared terms of output [(r, c)], and its norm, in units of [2^-298]. *)
Definition tm_ideal s A B kact r c := zsum kact (tm_term s A B r c).
Definition tm_norm s A B kact r c := zsum kact (fun k=>Z.abs (tm_term s A B r c k)).

Theorem tm_chain_terms : forall s A B kact r c,gt_arith s=GtTf32 ->
  gt_chain s A B kact r c=sg_chain_word (tm_src_a s A r) (tm_src_b s B r c) kact.
Proof.
  intros s A B kact r c Single;unfold gt_chain,sg_chain_word.
  generalize 0%Z;induction (seq 0 kact) as [|k rest IH];intros acc;[reflexivity|].
  cbn [fold_left];rewrite IH;f_equal.
  unfold gt_step;rewrite Single;unfold gt_tf32_step,tm_src_a,tm_src_b,gt_fma_word,fp32_fma_word;reflexivity.
Qed.

Lemma tm_zero_rna : tf32_rna_word 0=0.
Proof. vm_compute;reflexivity. Qed.
Lemma tm_zero_operand : mma_tf32_operandb (tf32_rna_word 0)=true /\ tc_units (tf32_rna_word 0)=0.
Proof.
  rewrite tm_zero_rna;destruct tc_zero_operand as [Zo Zu];split;[exact Zo|exact (sg_units_of _ _ Zu)].
Qed.
(** Words whose rounding is guarded round to finite TF32 words of at most [2^205] units. *)
Lemma tm_rna_finite : forall raw,floating_raw_valid Binary32 raw -> tc_smallb (tf32_rna_word raw)=true ->
  floating_finiteb (tf32_rna_word raw)=true /\ Z.abs (tc_units (tf32_rna_word raw))<=2^205.
Proof.
  intros raw Valid Small.
  destruct (tc_small_finite (tf32_rna_word raw) (tf32_rna_word_valid raw Valid) Small) as [F [u [U Bd]]].
  rewrite (tf32_rna_word_idempotent raw Valid) in F,U.
  apply Bool.andb_true_iff in F as [_ F].
  rewrite <-(sg_units_of _ _ U) in Bd;split;assumption.
Qed.
(** Under the no-subnormal premise on the raw word they are [mma.sync] operands. *)
Lemma tm_rna_operand : forall raw,floating_raw_valid Binary32 raw -> tc_smallb (tf32_rna_word raw)=true ->
  mma_tf32_not_subnormalb raw=true ->
  mma_tf32_operandb (tf32_rna_word raw)=true /\ Z.abs (tc_units (tf32_rna_word raw))<=2^205.
Proof.
  intros raw Valid Small Normal.
  pose proof (tc_raw_normal_rounded raw Valid Normal) as N.
  rewrite <-(tf32_rna_word_idempotent raw Valid) in N.
  destruct (tc_small_operand (tf32_rna_word raw) (tf32_rna_word_valid raw Valid) Small N) as [O [u [U Bd]]].
  rewrite (tf32_rna_word_idempotent raw Valid) in O,U.
  rewrite <-(sg_units_of _ _ U) in Bd;split;assumption.
Qed.

(** The guard's operand check on a rounded word (#1116): small and zero or not subnormal. *)
Lemma tm_rna_operand_ok : forall raw,floating_raw_valid Binary32 raw -> tc_okb (tf32_rna_word raw)=true ->
  mma_tf32_operandb (tf32_rna_word raw)=true /\ Z.abs (tc_units (tf32_rna_word raw))<=2^205.
Proof.
  intros raw Valid Ok;apply Bool.andb_true_iff in Ok as [Small N].
  destruct (tc_small_operand (tf32_rna_word raw) (tf32_rna_word_valid raw Valid) Small
    ltac:(rewrite (tf32_rna_word_idempotent raw Valid);exact N)) as [O [u [U Bd]]].
  rewrite (tf32_rna_word_idempotent raw Valid) in O,U.
  rewrite <-(sg_units_of _ _ U) in Bd;split;assumption.
Qed.

(** ** Chain limits
    At most [tm_kact_limit] K positions: [kact <= tm_fma_limit] source FMAs and
    [ceil(kact/8) <= tm_chain_limit] instructions. Every kept term of a guarded
    output is at most [2^410] units, so the norm is at most [tm_norm_limit]. *)
Definition tm_fma_limit : nat := tm_kact_limit.
Definition tm_chain_limit : nat := (tm_kact_limit/8)%nat.
Definition tm_norm_limit : Z := Z.of_nat tm_fma_limit*2^410.
Lemma tm_mma_headroom : tc_headroom_within tm_chain_limit tm_norm_limit.
Proof. split;[vm_compute;discriminate|vm_compute;discriminate]. Qed.
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].
(** A TF32 m16n8k8 profile the single-pass chains accept: eight products per
    output and headroom at the limits. *)
Definition tm_profile_admissible params :=
  mma_tf32_inner_dimension params=8%nat /\ tc_headroom_within_at params tm_chain_limit tm_norm_limit.
Theorem a100_tm_profile_admissible : tm_profile_admissible a100_mma_tf32_envelope_parameters.
Proof. split;[reflexivity|exact (proj1 (tc_headroom_within_profile _ _) tm_mma_headroom)]. Qed.

Section Terms.
Variable s:gt_shape.
Variables A B:nat->Z.
Variables kact r c:nat.
Hypothesis AValid:tc_words_valid A.
Hypothesis BValid:tc_words_valid B.
Hypothesis Small:forall k,(k<kact)%nat -> tc_smallb (tf32_rna_word (A (gt_a_index s r k)))=true /\ tc_smallb (tf32_rna_word (B (gt_b_index s r k c)))=true.
Hypothesis Limit:(kact<=tm_kact_limit)%nat.

Lemma tm_src_operands : forall k,(k<kact)%nat ->
  floating_finiteb (tm_src_a s A r k)=true /\ Z.abs (tc_units (tm_src_a s A r k))<=2^205 /\
  floating_finiteb (tm_src_b s B r c k)=true /\ Z.abs (tc_units (tm_src_b s B r c k))<=2^205.
Proof using AValid BValid Small Limit.
  intros k K;destruct (Small _ K) as [Sa Sb].
  destruct (tm_rna_finite _ (AValid _) Sa) as [Oa Ba].
  destruct (tm_rna_finite _ (BValid _) Sb) as [Ob Bb].
  unfold tm_src_a,tm_src_b;repeat split;assumption.
Qed.
Lemma tm_term_bound : forall k,(k<kact)%nat -> Z.abs (tm_term s A B r c k)<=2^410.
Proof using AValid BValid Small Limit.
  intros k K;destruct (tm_src_operands k K) as [_ [Ba [_ Bb]]].
  unfold tm_term;rewrite Z.abs_mul;change (2^410) with (2^205*2^205);apply Z.mul_le_mono_nonneg;lia.
Qed.
Lemma tm_norm_bound : tm_norm s A B kact r c<=tm_norm_limit.
Proof using AValid BValid Small Limit.
  unfold tm_norm.
  assert (Each:zsum kact (fun k=>Z.abs (tm_term s A B r c k))<=zsum kact (fun _=>2^410))
    by (apply zsum_le;intros k K;apply tm_term_bound,K).
  assert (Const:forall m,zsum m (fun _=>2^410)=Z.of_nat m*2^410) by (induction m;[reflexivity|rewrite zsum_succ,IHm;lia]).
  rewrite Const in Each;unfold tm_norm_limit,tm_fma_limit.
  assert (Z.of_nat kact*2^410<=Z.of_nat tm_kact_limit*2^410) by (apply Z.mul_le_mono_nonneg_r;lia).
  lia.
Qed.
End Terms.

(** ** The native chain of one output *)
Definition tm_left_words s t A kact tile rho st :=
  map (fun cc=>tf32_rna_word (sg_a_raw s t A kact tile rho (8*st+cc))) (seq 0 8).
Definition tm_right_words s t B kact tile gam st :=
  map (fun k=>tf32_rna_word (sg_b_raw s t B kact tile gam (8*st+k))) (seq 0 8).
Theorem tm_step_input_exact : forall s t A B kact tile m0 n0 st seed row col,(row<16)%nat -> (col<8)%nat ->
  tm_step_input s t A B kact tile m0 n0 st seed row col=
  {|mma_tf32_left:=tm_left_words s t A kact tile (m0+row) st;mma_tf32_right:=tm_right_words s t B kact tile (n0+col) st;
    mma_tf32_accumulator:=seed|}.
Proof.
  intros s t A B kact tile m0 n0 st seed row col Row Col;unfold tm_step_input,ptx_mma_input;f_equal.
  - unfold tm_left_words;apply map_ext_in;intros cc Hc;apply in_seq in Hc.
    unfold tm_a_register,ptx_a_lane,ptx_a_register.
    pose proof (Nat.div_mod row 8 ltac:(lia)) as Dr;pose proof (Nat.mod_upper_bound row 8 ltac:(lia)).
    pose proof (Nat.div_mod cc 4 ltac:(lia)) as Dc;pose proof (Nat.mod_upper_bound cc 4 ltac:(lia)).
    assert (Hr:(row/8<2)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
    assert (Hc4:(cc/4<2)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
    rewrite (tc_div_eq ((row mod 8)*4+cc mod 4) 4 (row mod 8) (cc mod 4)) by lia.
    rewrite (tc_mod_eq ((row mod 8)*4+cc mod 4) 4 (row mod 8) (cc mod 4)) by lia.
    rewrite (tc_mod_eq (row/8+2*(cc/4)) 2 (cc/4) (row/8)) by lia.
    rewrite (tc_div_eq (row/8+2*(cc/4)) 2 (cc/4) (row/8)) by lia.
    f_equal;f_equal;lia.
  - unfold tm_right_words;apply map_ext_in;intros k Hk;apply in_seq in Hk.
    unfold tm_b_register,ptx_b_lane,ptx_b_register.
    pose proof (Nat.div_mod k 4 ltac:(lia));pose proof (Nat.mod_upper_bound k 4 ltac:(lia)).
    rewrite (tc_div_eq (col*4+k mod 4) 4 col (k mod 4)) by lia.
    rewrite (tc_mod_eq (col*4+k mod 4) 4 col (k mod 4)) by lia.
    f_equal;f_equal;lia.
Qed.

Lemma tm_steps_bound : forall kact,(kact<=tm_kact_limit)%nat ->
  (kact<=8*tm_steps kact)%nat /\ (tm_steps kact<=tm_chain_limit)%nat.
Proof.
  intros kact Limit;unfold tm_steps,tm_chain_limit in *.
  pose proof (Nat.div_mod (kact+7) 8 ltac:(lia));pose proof (Nat.mod_upper_bound (kact+7) 8 ltac:(lia)).
  split;[lia|];assert (Steps:((kact+7)/8<=(tm_kact_limit+7)/8)%nat) by (apply Nat.div_le_mono;lia).
  change ((tm_kact_limit+7)/8)%nat with 2048%nat in Steps;change (tm_kact_limit/8)%nat with 2048%nat;lia.
Qed.

Lemma tm_arith_of : forall s,tm_shape_validb s=true -> gt_arith s=GtTf32.
Proof. intros s Valid;unfold tm_shape_validb in Valid;destruct (gt_arith s);[discriminate|discriminate|discriminate|reflexivity]. Qed.

Section Output.
Variable s:gt_shape.
Variable t:gt_tile.
Variables A B:nat->Z.
Variables kact tile rho gam:nat.
Hypothesis ShapeValid:tm_shape_validb s=true.
Hypothesis TileValid:sg_tile_validb s t=true.
Hypothesis AValid:tc_words_valid A.
Hypothesis BValid:tc_words_valid B.
Hypothesis Guard:tm_guardb s t A B kact tile=true.
Hypothesis Rho:(rho<gt_bm t)%nat.
Hypothesis Gam:(gam<gt_bn t)%nat.
Hypothesis Limit:(kact<=tm_kact_limit)%nat.
Let r:=(gt_row_base s t tile+rho)%nat.
Let c:=(gt_col_base s t tile+gam)%nat.

Lemma tm_geometry : gt_geometry s t.
Proof using TileValid. exact (sg_geometry_of s t TileValid). Qed.

Lemma tm_guard_a_ok : forall k,(k<kact)%nat -> tc_okb (tf32_rna_word (A (gt_a_index s r k)))=true.
Proof.
  intros k K;unfold tm_guardb in Guard;apply Bool.andb_true_iff in Guard as [Ga _].
  rewrite forallb_forall in Ga;specialize (Ga rho ltac:(apply in_seq;lia)).
  rewrite forallb_forall in Ga;apply Ga,in_seq;lia.
Qed.
Lemma tm_guard_b_ok : forall k,(k<kact)%nat -> tc_okb (tf32_rna_word (B (gt_b_index s r k c)))=true.
Proof.
  intros k K;unfold tm_guardb in Guard;apply Bool.andb_true_iff in Guard as [_ Gb].
  rewrite forallb_forall in Gb;specialize (Gb gam ltac:(apply in_seq;lia)).
  rewrite forallb_forall in Gb;unfold r,c;rewrite (gt_row_base_batch s t tm_geometry tile rho k _ Rho).
  apply Gb,in_seq;lia.
Qed.
Lemma tm_guard_a : forall k,(k<kact)%nat -> tc_smallb (tf32_rna_word (A (gt_a_index s r k)))=true.
Proof. intros k K;pose proof (tm_guard_a_ok k K) as Ok;apply Bool.andb_true_iff in Ok;tauto. Qed.
Lemma tm_guard_b : forall k,(k<kact)%nat -> tc_smallb (tf32_rna_word (B (gt_b_index s r k c)))=true.
Proof. intros k K;pose proof (tm_guard_b_ok k K) as Ok;apply Bool.andb_true_iff in Ok;tauto. Qed.
Lemma tm_a_raw_value : forall k,(k<kact)%nat -> sg_a_raw s t A kact tile rho k=A (gt_a_index s r k).
Proof. intros k K;unfold sg_a_raw;apply Nat.ltb_lt in K;rewrite K;reflexivity. Qed.
Lemma tm_b_raw_value : forall k,(k<kact)%nat -> sg_b_raw s t B kact tile gam k=B (gt_b_index s r k c).
Proof.
  intros k K;unfold sg_b_raw;apply Nat.ltb_lt in K;rewrite K.
  unfold r,c;rewrite (gt_row_base_batch s t tm_geometry tile rho k _ Rho);reflexivity.
Qed.

(** The product of the declared term at K position [k]. *)
Definition tm_pair_term (k:nat) :=
  tc_units (tf32_rna_word (sg_a_raw s t A kact tile rho k))*tc_units (tf32_rna_word (sg_b_raw s t B kact tile gam k)).
Lemma tm_pair_operands : forall k,
  mma_tf32_operandb (tf32_rna_word (sg_a_raw s t A kact tile rho k))=true /\
  mma_tf32_operandb (tf32_rna_word (sg_b_raw s t B kact tile gam k))=true.
Proof.
  intros k;destruct (Nat.ltb_spec k kact) as [K|K].
  - rewrite tm_a_raw_value,tm_b_raw_value by exact K.
    destruct (tm_rna_operand_ok _ (AValid _) (tm_guard_a_ok k K)) as [Oa _].
    destruct (tm_rna_operand_ok _ (BValid _) (tm_guard_b_ok k K)) as [Ob _].
    split;assumption.
  - unfold sg_a_raw,sg_b_raw;apply Nat.ltb_ge in K;rewrite K.
    destruct tm_zero_operand as [O _];split;exact O.
Qed.
Lemma tm_pair_zero : forall k,(kact<=k)%nat -> tm_pair_term k=0.
Proof.
  intros k K;unfold tm_pair_term,sg_a_raw,sg_b_raw;apply Nat.ltb_ge in K;rewrite K.
  destruct tm_zero_operand as [_ Z0];rewrite Z0;reflexivity.
Qed.
Lemma tm_pair_source : forall k,(k<kact)%nat -> tm_pair_term k=tm_term s A B r c k.
Proof.
  intros k K;unfold tm_pair_term,tm_term,tm_src_a,tm_src_b;rewrite tm_a_raw_value,tm_b_raw_value by exact K;reflexivity.
Qed.

Lemma tm_pair_products : forall st,
  mma_tf32_products (tm_left_words s t A kact tile rho st) (tm_right_words s t B kact tile gam st)=
  Some (map (fun cc=>tm_pair_term (8*st+cc)) (seq 0 8)).
Proof.
  intros st;unfold tm_left_words,tm_right_words.
  rewrite (tc_products_map (fun cc=>tf32_rna_word (sg_a_raw s t A kact tile rho (8*st+cc)))
    (fun cc=>tf32_rna_word (sg_b_raw s t B kact tile gam (8*st+cc)))).
  - reflexivity.
  - intros cc _;apply tm_pair_operands.
Qed.

Definition tm_pair st := (tm_left_words s t A kact tile rho st,tm_right_words s t B kact tile gam st).
Lemma tm_chain_products_steps : forall count,
  mma_tf32_chain_products (map tm_pair (seq 0 count))=
  Some (concat (map (fun st=>map (fun cc=>tm_pair_term (8*st+cc)) (seq 0 8)) (seq 0 count))).
Proof.
  intros count;induction count;[reflexivity|].
  rewrite seq_S,!map_app,concat_app.
  apply mma_tf32_chain_products_app;[exact IHcount|].
  cbn [map];unfold tm_pair;rewrite mma_tf32_chain_products_cons;rewrite tm_pair_products;cbn [mma_tf32_chain_products concat];rewrite ?app_nil_r;reflexivity.
Qed.

Definition tm_step_terms :=
  concat (map (fun st=>map (fun cc=>tm_pair_term (8*st+cc)) (seq 0 8)) (seq 0 (tm_steps kact))).

(** Instruction [st] reads K positions [8*st .. 8*st+7]; positions from [kact] on are zero. *)
Lemma tm_regroup : forall (f:nat->Z),
  (forall k,(kact<=k)%nat -> f k=0) ->
  zsum (tm_steps kact) (fun st=>zsum 8 (fun cc=>f (8*st+cc)%nat))=zsum kact f.
Proof.
  intros f Zero;destruct (tm_steps_bound kact Limit) as [Pad _].
  set (S0:=tm_steps kact) in *.
  transitivity (zsum (S0*8) f).
  { rewrite zsum_mul;apply zsum_ext;intros st _;apply zsum_ext;intros cc _;f_equal;lia. }
  replace (S0*8)%nat with (kact+(S0*8-kact))%nat by lia.
  rewrite zsum_add,(zsum_ext (S0*8-kact) _ (fun _=>0)),zsum_zero,Z.add_0_r;[reflexivity|].
  intros i _;apply Zero;lia.
Qed.

Lemma tm_sum_identity : mma_tf32_sum tm_step_terms=tm_ideal s A B kact r c.
Proof.
  unfold tm_step_terms;rewrite mma_tf32_sum_concat.
  rewrite (zsum_ext _ _ (fun st=>zsum 8 (fun cc=>tm_pair_term (8*st+cc)))) by
    (intros st _;apply mma_tf32_sum_map).
  rewrite (tm_regroup tm_pair_term tm_pair_zero).
  unfold tm_ideal;apply zsum_ext;intros k K;apply tm_pair_source,K.
Qed.
Lemma tm_abs_identity : mma_tf32_abs_sum tm_step_terms=tm_norm s A B kact r c.
Proof.
  unfold tm_step_terms;rewrite mma_tf32_abs_sum_concat.
  rewrite (zsum_ext _ _ (fun st=>zsum 8 (fun cc=>Z.abs (tm_pair_term (8*st+cc))))) by
    (intros st _;apply mma_tf32_abs_sum_map).
  rewrite (tm_regroup (fun k=>Z.abs (tm_pair_term k)) (fun k K=>f_equal Z.abs (tm_pair_zero k K))).
  unfold tm_norm;apply zsum_ext;intros k K;rewrite tm_pair_source by exact K;reflexivity.
Qed.

Lemma tm_native_chain_pairs : forall native sts seed final,
  tm_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8) sts seed final ->
  native_pairs_chain native (map tm_pair sts) seed final.
Proof.
  intros native sts seed final Chain;induction Chain;cbn;[constructor|].
  econstructor;[|exact IHChain].
  rewrite (tm_step_input_exact s t A B kact tile (16*(rho/16)) (8*(gam/8)) st seed (rho mod 16) (gam mod 8)
    ltac:(apply Nat.mod_upper_bound;lia) ltac:(apply Nat.mod_upper_bound;lia)) in H.
  replace (16*(rho/16)+rho mod 16)%nat with rho in H by (pose proof (Nat.div_mod rho 16 ltac:(lia));lia).
  replace (8*(gam/8)+gam mod 8)%nat with gam in H by (pose proof (Nat.div_mod gam 8 ltac:(lia));lia).
  exact H.
Qed.
Lemma tm_pairs_native_chain : forall native sts seed final,
  native_pairs_chain native (map tm_pair sts) seed final ->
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
Lemma tm_pair_lengths : forall sts,Forall (fun pair=>List.length (fst pair)=8%nat) (map tm_pair sts).
Proof.
  intros sts;apply Forall_forall;intros pair Member;apply in_map_iff in Member as [st [<- _]].
  cbn [fst tm_pair];unfold tm_left_words;rewrite length_map,length_seq;reflexivity.
Qed.

Lemma tm_source_small : forall k,(k<kact)%nat ->
  tc_smallb (tf32_rna_word (A (gt_a_index s r k)))=true /\ tc_smallb (tf32_rna_word (B (gt_b_index s r k c)))=true.
Proof using ShapeValid TileValid AValid BValid Guard Rho Gam Limit.
  intros k K;split;[apply tm_guard_a|apply tm_guard_b];exact K.
Qed.

(** Main per-output theorem. *)
Theorem tm_guarded_output_error_at : forall params,tm_profile_admissible params -> forall native value,
  mma_tf32_numerical_conformance params native ->
  tm_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8)
    (seq 0 (tm_steps kact)) 0 value ->
  exists units,floating_finite_units Binary32 value=Some units /\
  Z.abs (mma_tf32_seed_scale*units-tm_ideal s A B kact r c)<=
    tc_budget params (tm_steps kact*mma_tf32_rounding_allowances params) (tm_norm s A B kact r c).
Proof using ShapeValid TileValid AValid BValid Guard Rho Gam Limit.
  intros params [Inner Within] native value Conforming Chain.
  pose proof (tm_native_chain_pairs native _ 0 value Chain) as Pairs.
  pose proof (tm_chain_products_steps (tm_steps kact)) as Products;fold tm_step_terms in Products.
  assert (Count:(List.length (map tm_pair (seq 0 (tm_steps kact)))<=tm_chain_limit)%nat).
  { rewrite length_map,length_seq;destruct (tm_steps_bound kact Limit);lia. }
  assert (Norm:mma_tf32_abs_sum tm_step_terms<=tm_norm_limit).
  { rewrite tm_abs_identity.
    exact (tm_norm_bound s A B kact r c AValid BValid tm_source_small Limit). }
  destruct (native_pairs_chain_error_within_at params Inner _ _ Within native _ value tm_step_terms Conforming Pairs (tm_pair_lengths _) Products Count Norm)
    as [units [Units Bound]].
  rewrite length_map,length_seq,tm_sum_identity,tm_abs_identity in Bound.
  exists units;split;[exact Units|exact Bound].
Qed.
Theorem tm_guarded_output_error : forall native value,
  a100_mma_tf32_numerical_conformance native ->
  tm_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8)
    (seq 0 (tm_steps kact)) 0 value ->
  exists units,floating_finite_units Binary32 value=Some units /\
  Z.abs (mma_tf32_seed_scale*units-tm_ideal s A B kact r c)<=
    tc_a100_budget (tm_steps kact*10) (tm_norm s A B kact r c).
Proof. exact (tm_guarded_output_error_at _ a100_tm_profile_admissible). Qed.
Theorem tm_guarded_output_exists_at : forall params,tm_profile_admissible params -> forall native,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  exists value,tm_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8)
    (seq 0 (tm_steps kact)) 0 value.
Proof using ShapeValid TileValid AValid BValid Guard Rho Gam Limit.
  intros params [Inner Within] native Conforming Responds.
  pose proof (tm_chain_products_steps (tm_steps kact)) as Products;fold tm_step_terms in Products.
  assert (Count:(List.length (map tm_pair (seq 0 (tm_steps kact)))<=tm_chain_limit)%nat).
  { rewrite length_map,length_seq;destruct (tm_steps_bound kact Limit);lia. }
  assert (Norm:mma_tf32_abs_sum tm_step_terms<=tm_norm_limit).
  { rewrite tm_abs_identity.
    exact (tm_norm_bound s A B kact r c AValid BValid tm_source_small Limit). }
  destruct (native_pairs_chain_exists_within_at params Inner _ _ Within native _ tm_step_terms Conforming Responds (tm_pair_lengths _) Products Count Norm)
    as [value Chain].
  exists value;apply tm_pairs_native_chain;exact Chain.
Qed.
End Output.

(** ** Masked outputs (#1334)
    The staged origin of a tile is at most its first owned row and column, so every owned output of a tile lies in
    [[row0, row0+BM) x [col0, col0+BN)]: a zero tile discards every owned output, and an owned output the machine
    does not compute ([tm_keepb] false) has the declared word [+0]. *)
Lemma tm_row_base_le : forall s t tile,(gt_row_base s t tile<=gt_row0 s t tile)%nat.
Proof.
  intros s t tile;unfold gt_row_base,gt_row0;destruct (gt_batch_shift (gt_operands s)).
  - pose proof (Nat.le_min_l (gt_tile_row s t tile mod gt_batch_tiles s t*gt_bm t) (gt_batch_rows (gt_operands s)-gt_bm t)).
    pose proof (Nat.le_min_l (gt_tile_row s t tile/gt_batch_tiles s t*gt_batch_rows (gt_operands s)+
      Nat.min (gt_tile_row s t tile mod gt_batch_tiles s t*gt_bm t) (gt_batch_rows (gt_operands s)-gt_bm t))
      (gt_rows_cap s-gt_bm t)).
    lia.
  - apply Nat.le_min_l.
Qed.
Lemma tm_col_base_le : forall s t tile,(gt_col_base s t tile<=gt_col0 s t tile)%nat.
Proof. intros s t tile;apply Nat.le_min_l. Qed.

Lemma tm_zero_tile_discards : forall s t rows tile rho gam,(rho<gt_bm t)%nat -> (gam<gt_bn t)%nat ->
  sg_owned s t rows tile rho gam=true -> gt_zero_tileb s t tile=true ->
  gt_keepb (gt_mask s) (gt_row_base s t tile+rho) (gt_col_base s t tile+gam)=false.
Proof.
  intros s t rows tile rho gam Rho Gam Owned Zero.
  unfold sg_owned in Owned;repeat rewrite Bool.andb_true_iff in Owned;destruct Owned as [[R0 _] C0].
  apply Nat.leb_le in R0;apply Nat.leb_le in C0.
  pose proof (tm_row_base_le s t tile);pose proof (tm_col_base_le s t tile).
  unfold gt_zero_tileb in Zero;unfold gt_keepb.
  destruct (gt_mask s);[discriminate| |];apply Nat.leb_le in Zero;apply Nat.leb_gt;lia.
Qed.

(** The declared word of an owned output: the chain where the machine computes it, [+0] elsewhere. *)
Theorem tm_keepb_output : forall s t A B kact rows tile rho gam,(rho<gt_bm t)%nat -> (gam<gt_bn t)%nat ->
  sg_owned s t rows tile rho gam=true ->
  gt_output s A B kact (gt_row_base s t tile+rho) (gt_col_base s t tile+gam)=
  if tm_keepb s t tile rho gam then gt_chain s A B kact (gt_row_base s t tile+rho) (gt_col_base s t tile+gam) else 0.
Proof.
  intros s t A B kact rows tile rho gam Rho Gam Owned;unfold gt_output,tm_keepb.
  destruct (gt_zero_tileb s t tile) eqn:Zero;cbn [negb andb].
  - rewrite (tm_zero_tile_discards s t rows tile rho gam Rho Gam Owned Zero);reflexivity.
  - reflexivity.
Qed.
(** Without a mask the machine computes every output. *)
Lemma tm_keepb_unmasked : forall s t tile rho gam,gt_mask s=GtMaskNone -> tm_keepb s t tile rho gam=true.
Proof. intros s t tile rho gam Mask;unfold tm_keepb,gt_zero_tileb,gt_keepb;rewrite Mask;reflexivity. Qed.


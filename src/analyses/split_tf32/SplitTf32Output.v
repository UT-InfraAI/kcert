(** One guarded output of the split-TF32 GEMM machine (#433).

    - The split chain [gt_chain] of output [(r, c)] is the sequential FP32
      FMA chain over the [3*kact] TF32 terms
      [lo a_k * hi b_k, hi a_k * lo b_k, hi a_k * hi b_k] (k ascending)
      ([sg_chain_terms]); analyses/numerics/SplitTf32Numerics.v bounds it.
    - Machine side: the PTX fragment layout delivers to every scalar output,
      for instruction [j], the eight K positions [8*(j/3) ..] of its own A row
      and B column in part [j mod 3]; positions from [kact] on are zero words
      and contribute exact zero products. Under the device premise the
      [3*ceil(kact/8)] chained instructions return a finite word within
      [10] allowances per instruction of the same exact sum. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm SplitTf32Gemm.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaTerms Tf32MmaChain Tf32MmaOperands Tf32MmaOutput.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry GemmSourceIteration.
Import ListNotations.
Open Scope Z_scope.

(** ** The source chain as a chain of TF32 terms *)
Definition sg_src_a s (A:nat->Z) r t := sg_part_a (t mod 3) (A (gt_a_index s r (t/3))).
Definition sg_src_b s (B:nat->Z) r c t := sg_part_b (t mod 3) (B (gt_b_index s r (t/3) c)).
Definition sg_term s A B r c t := tc_units (sg_src_a s A r t)*tc_units (sg_src_b s B r c t).
(** The exact sum of the declared terms of output [(r, c)], and its norm, in units of [2^-298]. *)
Definition sg_ideal s A B kact r c := zsum (3*kact) (sg_term s A B r c).
Definition sg_norm s A B kact r c := zsum (3*kact) (fun t=>Z.abs (sg_term s A B r c t)).
(** The sequential FP32 FMA chain over two term sequences (as in Tf32SourceChain.v). *)
Definition sg_chain_word (a b:nat->Z) n := fold_left (fun acc t=>fp32_fma_word (a t) (b t) acc) (seq 0 n) 0%Z.

Lemma sg_three_mod : forall k p,(p<3)%nat -> ((3*k+p) mod 3=p /\ (3*k+p)/3=k)%nat.
Proof. intros k p P;split;[apply (tc_mod_eq _ _ k)|apply (tc_div_eq _ _ _ p)];lia. Qed.

Theorem sg_chain_terms : forall s A B kact r c,gt_arith s=GtSplitTf32 ->
  gt_chain s A B kact r c=sg_chain_word (sg_src_a s A r) (sg_src_b s B r c) (3*kact).
Proof.
  intros s A B kact r c Split;unfold gt_chain,sg_chain_word.
  induction kact as [|k IH];[reflexivity|].
  rewrite seq_S,fold_left_app,IH.
  replace (3*S k)%nat with (3*k+3)%nat by lia.
  rewrite seq_app,fold_left_app;cbn [seq fold_left Nat.add].
  unfold gt_step;rewrite Split;unfold gt_split_step.
  destruct (sg_three_mod k 0 ltac:(lia)) as [M0 D0];destruct (sg_three_mod k 1 ltac:(lia)) as [M1 D1];
    destruct (sg_three_mod k 2 ltac:(lia)) as [M2 D2].
  rewrite Nat.add_0_r in M0,D0.
  replace (S (3*k))%nat with (3*k+1)%nat by lia;replace (S (3*k+1))%nat with (3*k+2)%nat by lia.
  unfold sg_src_a,sg_src_b;rewrite M0,D0,M1,D1,M2,D2;cbn [sg_part_a sg_part_b Nat.eqb].
  unfold gt_fma_word,fp32_fma_word;reflexivity.
Qed.

Lemma sg_units_of : forall w u,floating_finite_units Binary32 w=Some u -> tc_units w=u.
Proof. intros w u U;unfold tc_units;rewrite U;reflexivity. Qed.
(** Guarded raw words split into finite TF32 words of at most [2^205] units. *)
Lemma sg_split_finite : forall part raw,floating_raw_valid Binary32 raw -> sg_smallb raw=true ->
  floating_finiteb (sg_part_a part raw)=true /\ Z.abs (tc_units (sg_part_a part raw))<=2^205 /\
  floating_finiteb (sg_part_b part raw)=true /\ Z.abs (tc_units (sg_part_b part raw))<=2^205.
Proof.
  intros part raw Valid Small;unfold sg_smallb in Small;apply Bool.andb_true_iff in Small as [Sw Sd].
  destruct (tc_small_finite raw Valid Sw) as [Fh [uh [Uh Bh]]].
  destruct (tc_small_finite _ (gm_binary_word_valid ComputeSubtract raw (tf32_rna_word raw)) Sd) as [Fl [ul [Ul Bl]]].
  apply Bool.andb_true_iff in Fh as [_ Fh];apply Bool.andb_true_iff in Fl as [_ Fl].
  rewrite <-(sg_units_of _ _ Uh) in Bh;rewrite <-(sg_units_of _ _ Ul) in Bl.
  unfold sg_part_a,sg_part_b,gt_split_hi,gt_split_lo;destruct (Nat.eqb part 0),(Nat.eqb part 1);repeat split;assumption.
Qed.
(** The operand class the split routes need (#1026): each guarded word splits into two zero-or-normal TF32
    words. A split-normal caller word ([ValuePremise.split_normal_premise_wordb]) has it
    ([SplitTf32ConvVirtual.sg_split_ok_of_normal]). *)
Definition sg_words_split_ok (words:nat->Z) := forall i,tc_smallb (words i)=true ->
  mma_tf32_not_subnormalb (gt_split_hi (words i))=true /\ mma_tf32_not_subnormalb (gt_split_lo (words i))=true.
(** Under that class they are [mma.sync] operands. *)
Lemma sg_split_operands : forall part raw,floating_raw_valid Binary32 raw -> sg_smallb raw=true ->
  mma_tf32_not_subnormalb (gt_split_hi raw)=true -> mma_tf32_not_subnormalb (gt_split_lo raw)=true ->
  mma_tf32_operandb (sg_part_a part raw)=true /\ Z.abs (tc_units (sg_part_a part raw))<=2^205 /\
  mma_tf32_operandb (sg_part_b part raw)=true /\ Z.abs (tc_units (sg_part_b part raw))<=2^205.
Proof.
  intros part raw Valid Small Hi Lo;unfold sg_smallb in Small;apply Bool.andb_true_iff in Small as [Sw Sd].
  destruct (tc_small_operand raw Valid Sw Hi) as [Oh [uh [Uh Bh]]].
  destruct (tc_small_operand _ (gm_binary_word_valid ComputeSubtract raw (tf32_rna_word raw)) Sd Lo) as [Ol [ul [Ul Bl]]].
  rewrite <-(sg_units_of _ _ Uh) in Bh;rewrite <-(sg_units_of _ _ Ul) in Bl.
  unfold sg_part_a,sg_part_b,gt_split_hi,gt_split_lo in *;destruct (Nat.eqb part 0),(Nat.eqb part 1);repeat split;assumption.
Qed.
Lemma sg_zero_split : gt_split_hi 0=0 /\ gt_split_lo 0=0.
Proof. split;vm_compute;reflexivity. Qed.
Lemma sg_zero_operands : forall part,
  mma_tf32_operandb (sg_part_a part 0)=true /\ tc_units (sg_part_a part 0)=0 /\
  mma_tf32_operandb (sg_part_b part 0)=true /\ tc_units (sg_part_b part 0)=0.
Proof.
  intros part;destruct sg_zero_split as [H L];destruct tc_zero_operand as [Zo Zu].
  assert (U0:tc_units 0=0) by exact (sg_units_of _ _ Zu).
  unfold sg_part_a,sg_part_b;destruct (Nat.eqb part 0),(Nat.eqb part 1);rewrite ?H,?L;repeat split;assumption.
Qed.

(** ** Chain limits of the split machine (#444)
    At most [sg_kact_limit] K positions: [3*kact <= sg_fma_limit] source FMAs
    and [3*ceil(kact/8) <= sg_chain_limit] instructions. Every kept term of a
    guarded output is at most [2^410] units, so the norm is at most
    [sg_norm_limit]; at that norm the chained instruction inputs stay inside
    the device guard ([sg_mma_headroom], computed once). *)
Definition sg_fma_limit : nat := 3*sg_kact_limit.
Definition sg_chain_limit : nat := 3*(sg_kact_limit/8).
Definition sg_norm_limit : Z := Z.of_nat sg_fma_limit*2^410.
Lemma sg_mma_headroom : tc_headroom_within sg_chain_limit sg_norm_limit.
Proof. split;[vm_compute;discriminate|vm_compute;discriminate]. Qed.
(** The A100 instances below are checked by conversion against the profile theorems; the
    budget recursion is compared by its arguments, never unfolded (#561). *)
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].
(** A TF32 m16n8k8 profile the split chains accept (#561): eight products per
    output and headroom at the split limits. *)
Definition sg_profile_admissible params :=
  mma_tf32_inner_dimension params=8%nat /\ tc_headroom_within_at params sg_chain_limit sg_norm_limit.
Theorem a100_sg_profile_admissible : sg_profile_admissible a100_mma_tf32_envelope_parameters.
Proof. split;[reflexivity|exact (proj1 (tc_headroom_within_profile _ _) sg_mma_headroom)]. Qed.

Section Terms.
Variable s:gt_shape.
Variables A B:nat->Z.
Variables kact r c:nat.
Hypothesis Split:gt_arith s=GtSplitTf32.
Hypothesis AValid:tc_words_valid A.
Hypothesis BValid:tc_words_valid B.
Hypothesis Small:forall k,(k<kact)%nat -> sg_smallb (A (gt_a_index s r k))=true /\ sg_smallb (B (gt_b_index s r k c))=true.
Hypothesis Limit:(kact<=sg_kact_limit)%nat.

Lemma sg_src_operands : forall t,(t<3*kact)%nat ->
  floating_finiteb (sg_src_a s A r t)=true /\ Z.abs (tc_units (sg_src_a s A r t))<=2^205 /\
  floating_finiteb (sg_src_b s B r c t)=true /\ Z.abs (tc_units (sg_src_b s B r c t))<=2^205.
Proof using Split AValid BValid Small Limit.
  intros t T;assert (K:(t/3<kact)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
  destruct (Small _ K) as [Sa Sb].
  destruct (sg_split_finite (t mod 3) _ (AValid _) Sa) as [Oa [Ba _]].
  destruct (sg_split_finite (t mod 3) _ (BValid _) Sb) as [_ [_ [Ob Bb]]].
  unfold sg_src_a,sg_src_b;repeat split;assumption.
Qed.
Lemma sg_term_bound : forall t,(t<3*kact)%nat -> Z.abs (sg_term s A B r c t)<=2^410.
Proof using Split AValid BValid Small Limit.
  intros t T;destruct (sg_src_operands t T) as [_ [Ba [_ Bb]]].
  unfold sg_term;rewrite Z.abs_mul;change (2^410) with (2^205*2^205);apply Z.mul_le_mono_nonneg;lia.
Qed.
Lemma sg_norm_bound : sg_norm s A B kact r c<=sg_norm_limit.
Proof using Split AValid BValid Small Limit.
  unfold sg_norm.
  assert (Each:zsum (3*kact) (fun t=>Z.abs (sg_term s A B r c t))<=zsum (3*kact) (fun _=>2^410))
    by (apply zsum_le;intros t T;apply sg_term_bound,T).
  assert (Const:forall m,zsum m (fun _=>2^410)=Z.of_nat m*2^410) by (induction m;[reflexivity|rewrite zsum_succ,IHm;lia]).
  rewrite Const in Each;unfold sg_norm_limit,sg_fma_limit.
  assert (Z.of_nat (3*kact)*2^410<=Z.of_nat (3*sg_kact_limit)*2^410) by (apply Z.mul_le_mono_nonneg_r;lia).
  lia.
Qed.
End Terms.

(** ** The native chain of one output *)
Definition sg_left_words s t A kact tile rho j :=
  map (fun cc=>sg_part_a (j mod 3) (sg_a_raw s t A kact tile rho (8*(j/3)+cc))) (seq 0 8).
Definition sg_right_words s t B kact tile gam j :=
  map (fun k=>sg_part_b (j mod 3) (sg_b_raw s t B kact tile gam (8*(j/3)+k))) (seq 0 8).
Theorem sg_step_input_exact : forall s t A B kact tile m0 n0 j seed row col,(row<16)%nat -> (col<8)%nat ->
  sg_step_input s t A B kact tile m0 n0 j seed row col=
  {|mma_tf32_left:=sg_left_words s t A kact tile (m0+row) j;mma_tf32_right:=sg_right_words s t B kact tile (n0+col) j;
    mma_tf32_accumulator:=seed|}.
Proof.
  intros s t A B kact tile m0 n0 j seed row col Row Col;unfold sg_step_input,ptx_mma_input;f_equal.
  - unfold sg_left_words;apply map_ext_in;intros cc Hc;apply in_seq in Hc.
    unfold sg_a_register,ptx_a_lane,ptx_a_register.
    pose proof (Nat.div_mod row 8 ltac:(lia)) as Dr;pose proof (Nat.mod_upper_bound row 8 ltac:(lia)).
    pose proof (Nat.div_mod cc 4 ltac:(lia)) as Dc;pose proof (Nat.mod_upper_bound cc 4 ltac:(lia)).
    assert (Hr:(row/8<2)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
    assert (Hc4:(cc/4<2)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
    rewrite (tc_div_eq ((row mod 8)*4+cc mod 4) 4 (row mod 8) (cc mod 4)) by lia.
    rewrite (tc_mod_eq ((row mod 8)*4+cc mod 4) 4 (row mod 8) (cc mod 4)) by lia.
    rewrite (tc_mod_eq (row/8+2*(cc/4)) 2 (cc/4) (row/8)) by lia.
    rewrite (tc_div_eq (row/8+2*(cc/4)) 2 (cc/4) (row/8)) by lia.
    f_equal;f_equal;lia.
  - unfold sg_right_words;apply map_ext_in;intros k Hk;apply in_seq in Hk.
    unfold sg_b_register,ptx_b_lane,ptx_b_register.
    pose proof (Nat.div_mod k 4 ltac:(lia));pose proof (Nat.mod_upper_bound k 4 ltac:(lia)).
    rewrite (tc_div_eq (col*4+k mod 4) 4 col (k mod 4)) by lia.
    rewrite (tc_mod_eq (col*4+k mod 4) 4 col (k mod 4)) by lia.
    f_equal;f_equal;lia.
Qed.

Lemma sg_steps_bound : forall kact,(kact<=sg_kact_limit)%nat ->
  (kact<=8*sg_steps kact)%nat /\ (sg_instructions kact<=sg_chain_limit)%nat.
Proof.
  intros kact Limit;unfold sg_instructions,sg_steps,sg_chain_limit in *.
  pose proof (Nat.div_mod (kact+7) 8 ltac:(lia));pose proof (Nat.mod_upper_bound (kact+7) 8 ltac:(lia)).
  split;[lia|];assert (Steps:((kact+7)/8<=(sg_kact_limit+7)/8)%nat) by (apply Nat.div_le_mono;lia).
  change ((sg_kact_limit+7)/8)%nat with 1280%nat in Steps;change (sg_kact_limit/8)%nat with 1280%nat;lia.
Qed.

Lemma sg_split_arith_of : forall s,sg_shape_validb s=true -> gt_arith s=GtSplitTf32.
Proof. intros s Valid;unfold sg_shape_validb in Valid;destruct (gt_arith s);[discriminate|discriminate|reflexivity|discriminate]. Qed.
Lemma sg_geometry_of : forall s t,sg_tile_validb s t=true -> gt_geometry s t.
Proof.
  intros s t Valid;unfold sg_tile_validb in Valid;repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[V _] _];exact (gt_validb_geometry _ _ V).
Qed.
Lemma sg_tile_sixteen : forall s t,sg_tile_validb s t=true -> (gt_bm t mod 16=0 /\ gt_bn t mod 8=0)%nat.
Proof.
  intros s t Valid;unfold sg_tile_validb in Valid;repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[_ M] N];apply Nat.eqb_eq in M,N;split;assumption.
Qed.

Section Output.
Variable s:gt_shape.
Variable t:gt_tile.
Variables A B:nat->Z.
Variables kact tile rho gam:nat.
Hypothesis ShapeValid:sg_shape_validb s=true.
Hypothesis TileValid:sg_tile_validb s t=true.
Hypothesis AValid:tc_words_valid A.
Hypothesis BValid:tc_words_valid B.
Hypothesis ASplit:sg_words_split_ok A.
Hypothesis BSplit:sg_words_split_ok B.
Hypothesis Guard:sg_guardb s t A B kact tile=true.
Hypothesis Rho:(rho<gt_bm t)%nat.
Hypothesis Gam:(gam<gt_bn t)%nat.
Hypothesis Limit:(kact<=sg_kact_limit)%nat.
Let r:=(gt_row_base s t tile+rho)%nat.
Let c:=(gt_col_base s t tile+gam)%nat.

Lemma sg_split_arith : gt_arith s=GtSplitTf32.
Proof using ShapeValid. exact (sg_split_arith_of s ShapeValid). Qed.
Lemma sg_geometry : gt_geometry s t.
Proof using TileValid. exact (sg_geometry_of s t TileValid). Qed.

Lemma sg_guard_a : forall k,(k<kact)%nat -> sg_smallb (A (gt_a_index s r k))=true.
Proof.
  intros k K;unfold sg_guardb in Guard;apply Bool.andb_true_iff in Guard as [Ga _].
  rewrite forallb_forall in Ga;specialize (Ga rho ltac:(apply in_seq;lia)).
  rewrite forallb_forall in Ga;apply Ga,in_seq;lia.
Qed.
Lemma sg_guard_b : forall k,(k<kact)%nat -> sg_smallb (B (gt_b_index s r k c))=true.
Proof.
  intros k K;unfold sg_guardb in Guard;apply Bool.andb_true_iff in Guard as [_ Gb].
  rewrite forallb_forall in Gb;specialize (Gb gam ltac:(apply in_seq;lia)).
  rewrite forallb_forall in Gb;unfold r,c;rewrite (gt_row_base_batch s t sg_geometry tile rho k _ Rho).
  apply Gb,in_seq;lia.
Qed.
Lemma sg_a_raw_value : forall k,(k<kact)%nat -> sg_a_raw s t A kact tile rho k=A (gt_a_index s r k).
Proof. intros k K;unfold sg_a_raw;apply Nat.ltb_lt in K;rewrite K;reflexivity. Qed.
Lemma sg_b_raw_value : forall k,(k<kact)%nat -> sg_b_raw s t B kact tile gam k=B (gt_b_index s r k c).
Proof.
  intros k K;unfold sg_b_raw;apply Nat.ltb_lt in K;rewrite K.
  unfold r,c;rewrite (gt_row_base_batch s t sg_geometry tile rho k _ Rho);reflexivity.
Qed.

(** The products of the declared terms: part [p] at K position [k]. *)
Definition sg_pair_term (p k:nat) :=
  tc_units (sg_part_a p (sg_a_raw s t A kact tile rho k))*tc_units (sg_part_b p (sg_b_raw s t B kact tile gam k)).
Lemma sg_pair_operands : forall p k,
  mma_tf32_operandb (sg_part_a p (sg_a_raw s t A kact tile rho k))=true /\
  mma_tf32_operandb (sg_part_b p (sg_b_raw s t B kact tile gam k))=true.
Proof.
  intros p k;destruct (Nat.ltb_spec k kact) as [K|K].
  - rewrite sg_a_raw_value,sg_b_raw_value by exact K.
    pose proof (sg_guard_a k K) as Ga;pose proof (sg_guard_b k K) as Gb.
    destruct (ASplit _ (proj1 (proj1 (Bool.andb_true_iff _ _) Ga))) as [Ha La].
    destruct (BSplit _ (proj1 (proj1 (Bool.andb_true_iff _ _) Gb))) as [Hb Lb].
    destruct (sg_split_operands p _ (AValid _) Ga Ha La) as [Oa _].
    destruct (sg_split_operands p _ (BValid _) Gb Hb Lb) as [_ [_ [Ob _]]].
    split;assumption.
  - unfold sg_a_raw,sg_b_raw;apply Nat.ltb_ge in K;rewrite K.
    destruct (sg_zero_operands p) as [Oa [_ [Ob _]]];split;assumption.
Qed.
Lemma sg_pair_zero : forall p k,(kact<=k)%nat -> sg_pair_term p k=0.
Proof.
  intros p k K;unfold sg_pair_term,sg_a_raw,sg_b_raw;apply Nat.ltb_ge in K;rewrite K.
  destruct (sg_zero_operands p) as [_ [Za _]];rewrite Za;reflexivity.
Qed.
Lemma sg_pair_source : forall p k,(p<3)%nat -> (k<kact)%nat -> sg_pair_term p k=sg_term s A B r c (3*k+p).
Proof.
  intros p k P K;destruct (sg_three_mod k p P) as [M D].
  unfold sg_pair_term,sg_term,sg_src_a,sg_src_b;rewrite M,D,sg_a_raw_value,sg_b_raw_value by exact K;reflexivity.
Qed.

Lemma sg_pair_products : forall j,
  mma_tf32_products (sg_left_words s t A kact tile rho j) (sg_right_words s t B kact tile gam j)=
  Some (map (fun cc=>sg_pair_term (j mod 3) (8*(j/3)+cc)) (seq 0 8)).
Proof.
  intros j;unfold sg_left_words,sg_right_words.
  rewrite (tc_products_map (fun cc=>sg_part_a (j mod 3) (sg_a_raw s t A kact tile rho (8*(j/3)+cc)))
    (fun cc=>sg_part_b (j mod 3) (sg_b_raw s t B kact tile gam (8*(j/3)+cc)))).
  - reflexivity.
  - intros cc _;apply sg_pair_operands.
Qed.

Definition sg_pair j := (sg_left_words s t A kact tile rho j,sg_right_words s t B kact tile gam j).
Lemma sg_chain_products_steps : forall count,
  mma_tf32_chain_products (map sg_pair (seq 0 count))=
  Some (concat (map (fun j=>map (fun cc=>sg_pair_term (j mod 3) (8*(j/3)+cc)) (seq 0 8)) (seq 0 count))).
Proof.
  intros count;induction count;[reflexivity|].
  rewrite seq_S,!map_app,concat_app.
  apply mma_tf32_chain_products_app;[exact IHcount|].
  cbn [map];unfold sg_pair;rewrite mma_tf32_chain_products_cons;rewrite sg_pair_products;cbn [mma_tf32_chain_products concat];rewrite ?app_nil_r;reflexivity.
Qed.

Definition sg_step_terms :=
  concat (map (fun j=>map (fun cc=>sg_pair_term (j mod 3) (8*(j/3)+cc)) (seq 0 8)) (seq 0 (sg_instructions kact))).

(** Instructions [3*st + p] read part [p] of K step [st]; regroup by K position. *)
Lemma sg_regroup : forall (f:nat->nat->Z),
  (forall p k,(kact<=k)%nat -> f p k=0) ->
  zsum (sg_instructions kact) (fun j=>zsum 8 (fun cc=>f (j mod 3)%nat (8*(j/3)+cc)%nat))=
  zsum (3*kact) (fun u=>f (u mod 3)%nat (u/3)%nat).
Proof.
  intros f Zero;destruct (sg_steps_bound kact Limit) as [Pad _].
  unfold sg_instructions;set (S0:=sg_steps kact) in *.
  replace (3*S0)%nat with (S0*3)%nat by lia.
  rewrite zsum_mul.
  transitivity (zsum S0 (fun st=>zsum 8 (fun cc=>zsum 3 (fun p=>f p (8*st+cc)%nat)))).
  { apply zsum_ext;intros st _.
    transitivity (zsum 3 (fun p=>zsum 8 (fun cc=>f p (8*st+cc)%nat)));[|apply zsum_swap].
    apply zsum_ext;intros p P;apply zsum_ext;intros cc _.
    rewrite (tc_mod_eq (st*3+p) 3 st p),(tc_div_eq (st*3+p) 3 st p) by lia;reflexivity. }
  transitivity (zsum (S0*8) (fun k=>zsum 3 (fun p=>f p k))).
  { rewrite zsum_mul;apply zsum_ext;intros st _;apply zsum_ext;intros cc _;apply zsum_ext;intros p _;f_equal;lia. }
  replace (S0*8)%nat with (kact+(S0*8-kact))%nat by lia.
  rewrite zsum_add,(zsum_ext (S0*8-kact) _ (fun _=>0)),zsum_zero,Z.add_0_r.
  - replace (3*kact)%nat with (kact*3)%nat by lia;rewrite zsum_mul.
    apply zsum_ext;intros k _;apply zsum_ext;intros p P.
    rewrite (tc_mod_eq (k*3+p) 3 k p),(tc_div_eq (k*3+p) 3 k p) by lia;reflexivity.
  - intros i _;cbn beta;rewrite (zsum_ext 3 _ (fun _=>0));[apply zsum_zero|intros p _;apply Zero;lia].
Qed.

Lemma sg_sum_identity : mma_tf32_sum sg_step_terms=sg_ideal s A B kact r c.
Proof.
  unfold sg_step_terms;rewrite mma_tf32_sum_concat.
  rewrite (zsum_ext _ _ (fun j=>zsum 8 (fun cc=>sg_pair_term (j mod 3) (8*(j/3)+cc)))) by
    (intros j _;apply mma_tf32_sum_map).
  pose proof (sg_regroup sg_pair_term (fun p k K=>sg_pair_zero p k K)) as R;cbn beta in R;rewrite R;clear R.
  unfold sg_ideal;apply zsum_ext;intros u U.
  assert (D:u=(3*(u/3)+u mod 3)%nat) by (apply Nat.div_mod;lia).
  rewrite (sg_pair_source (u mod 3) (u/3)) by (try apply Nat.mod_upper_bound;try apply Nat.Div0.div_lt_upper_bound;lia).
  rewrite <-D;reflexivity.
Qed.
Lemma sg_abs_identity : mma_tf32_abs_sum sg_step_terms=sg_norm s A B kact r c.
Proof.
  unfold sg_step_terms;rewrite mma_tf32_abs_sum_concat.
  rewrite (zsum_ext _ _ (fun j=>zsum 8 (fun cc=>Z.abs (sg_pair_term (j mod 3) (8*(j/3)+cc))))) by
    (intros j _;apply mma_tf32_abs_sum_map).
  pose proof (sg_regroup (fun p k=>Z.abs (sg_pair_term p k)) (fun p k K=>f_equal Z.abs (sg_pair_zero p k K))) as R;
    cbn beta in R;rewrite R;clear R.
  unfold sg_norm;apply zsum_ext;intros u U.
  assert (D:u=(3*(u/3)+u mod 3)%nat) by (apply Nat.div_mod;lia).
  rewrite (sg_pair_source (u mod 3) (u/3)) by (try apply Nat.mod_upper_bound;try apply Nat.Div0.div_lt_upper_bound;lia).
  rewrite <-D;reflexivity.
Qed.

Lemma sg_native_chain_pairs : forall native js seed final,
  sg_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8) js seed final ->
  native_pairs_chain native (map sg_pair js) seed final.
Proof.
  intros native js seed final Chain;induction Chain;cbn;[constructor|].
  econstructor;[|exact IHChain].
  rewrite (sg_step_input_exact s t A B kact tile (16*(rho/16)) (8*(gam/8)) j seed (rho mod 16) (gam mod 8)
    ltac:(apply Nat.mod_upper_bound;lia) ltac:(apply Nat.mod_upper_bound;lia)) in H.
  replace (16*(rho/16)+rho mod 16)%nat with rho in H by (pose proof (Nat.div_mod rho 16 ltac:(lia));lia).
  replace (8*(gam/8)+gam mod 8)%nat with gam in H by (pose proof (Nat.div_mod gam 8 ltac:(lia));lia).
  exact H.
Qed.
Lemma sg_pairs_native_chain : forall native js seed final,
  native_pairs_chain native (map sg_pair js) seed final ->
  sg_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8) js seed final.
Proof.
  intros native js;induction js as [|j rest IH];intros seed final Chain;cbn in Chain;inversion Chain;subst.
  - constructor.
  - econstructor;[|apply IH;eassumption].
    rewrite (sg_step_input_exact s t A B kact tile (16*(rho/16)) (8*(gam/8)) j seed (rho mod 16) (gam mod 8)
      ltac:(apply Nat.mod_upper_bound;lia) ltac:(apply Nat.mod_upper_bound;lia)).
    replace (16*(rho/16)+rho mod 16)%nat with rho by (pose proof (Nat.div_mod rho 16 ltac:(lia));lia).
    replace (8*(gam/8)+gam mod 8)%nat with gam by (pose proof (Nat.div_mod gam 8 ltac:(lia));lia).
    eassumption.
Qed.
Lemma sg_pair_lengths : forall js,Forall (fun pair=>List.length (fst pair)=8%nat) (map sg_pair js).
Proof.
  intros js;apply Forall_forall;intros pair Member;apply in_map_iff in Member as [j [<- _]].
  cbn [fst sg_pair];unfold sg_left_words;rewrite length_map,length_seq;reflexivity.
Qed.

Lemma sg_source_small : forall k,(k<kact)%nat ->
  sg_smallb (A (gt_a_index s r k))=true /\ sg_smallb (B (gt_b_index s r k c))=true.
Proof using ShapeValid TileValid AValid BValid Guard Rho Gam Limit.
  intros k K;split;[apply sg_guard_a|apply sg_guard_b];exact K.
Qed.

(** Main per-output theorem. *)
Theorem sg_guarded_output_error_at : forall params,sg_profile_admissible params -> forall native value,
  mma_tf32_numerical_conformance params native ->
  sg_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8)
    (seq 0 (sg_instructions kact)) 0 value ->
  exists units,floating_finite_units Binary32 value=Some units /\
  Z.abs (mma_tf32_seed_scale*units-sg_ideal s A B kact r c)<=
    tc_budget params (sg_instructions kact*mma_tf32_rounding_allowances params) (sg_norm s A B kact r c).
Proof using ShapeValid TileValid AValid BValid ASplit BSplit Guard Rho Gam Limit.
  intros params [Inner Within] native value Conforming Chain.
  pose proof (sg_native_chain_pairs native _ 0 value Chain) as Pairs.
  pose proof (sg_chain_products_steps (sg_instructions kact)) as Products;fold sg_step_terms in Products.
  assert (Count:(List.length (map sg_pair (seq 0 (sg_instructions kact)))<=sg_chain_limit)%nat).
  { rewrite length_map,length_seq;destruct (sg_steps_bound kact Limit);lia. }
  assert (Norm:mma_tf32_abs_sum sg_step_terms<=sg_norm_limit).
  { rewrite sg_abs_identity.
    exact (sg_norm_bound s A B kact r c sg_split_arith AValid BValid sg_source_small Limit). }
  destruct (native_pairs_chain_error_within_at params Inner _ _ Within native _ value sg_step_terms Conforming Pairs (sg_pair_lengths _) Products Count Norm)
    as [units [Units Bound]].
  rewrite length_map,length_seq,sg_sum_identity,sg_abs_identity in Bound.
  exists units;split;[exact Units|exact Bound].
Qed.
Theorem sg_guarded_output_error : forall native value,
  a100_mma_tf32_numerical_conformance native ->
  sg_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8)
    (seq 0 (sg_instructions kact)) 0 value ->
  exists units,floating_finite_units Binary32 value=Some units /\
  Z.abs (mma_tf32_seed_scale*units-sg_ideal s A B kact r c)<=
    tc_a100_budget (sg_instructions kact*10) (sg_norm s A B kact r c).
Proof. exact (sg_guarded_output_error_at _ a100_sg_profile_admissible). Qed.
Theorem sg_guarded_output_exists_at : forall params,sg_profile_admissible params -> forall native,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  exists value,sg_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8)
    (seq 0 (sg_instructions kact)) 0 value.
Proof using ShapeValid TileValid AValid BValid ASplit BSplit Guard Rho Gam Limit.
  intros params [Inner Within] native Conforming Responds.
  pose proof (sg_chain_products_steps (sg_instructions kact)) as Products;fold sg_step_terms in Products.
  assert (Count:(List.length (map sg_pair (seq 0 (sg_instructions kact)))<=sg_chain_limit)%nat).
  { rewrite length_map,length_seq;destruct (sg_steps_bound kact Limit);lia. }
  assert (Norm:mma_tf32_abs_sum sg_step_terms<=sg_norm_limit).
  { rewrite sg_abs_identity.
    exact (sg_norm_bound s A B kact r c sg_split_arith AValid BValid sg_source_small Limit). }
  destruct (native_pairs_chain_exists_within_at params Inner _ _ Within native _ sg_step_terms Conforming Responds (sg_pair_lengths _) Products Count Norm)
    as [value Chain].
  exists value;apply sg_pairs_native_chain;exact Chain.
Qed.
Theorem sg_guarded_output_exists : forall native,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  exists value,sg_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8)
    (seq 0 (sg_instructions kact)) 0 value.
Proof. exact (sg_guarded_output_exists_at _ a100_sg_profile_admissible). Qed.

End Output.

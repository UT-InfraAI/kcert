(** * Published outputs of the TF32 [wgmma] machine (#578).
    Every theorem that uses the hardware takes the device premise
    [wgmma_tf32_numerical_conformance params native] of a profile [params]
    as an explicit hypothesis, with [wg_profile_admissible params] (eight
    products per output and headroom for [wg_chain_limit] = 2048 chained
    instructions over a norm of [wg_norm_limit] = [2^424] units, #583: the
    machine accepts K up to 16384). Under the guard, an output that a warpgroup
    publishes is a finite word within
    [tc_budget params (K/8 * allowances) norm] units of [2^-298] of the exact
    dot [sum_k units(A[m][k]) * units(B[n][k])] of the TF32-rounded operands;
    otherwise it is the declared source chain. The documented-derived
    parameters are admissible, so the statements also hold for
    [h100_wgmma_tf32_documented_conformance native]. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction WgmmaTf32Contraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaTerms Tf32MmaChain Tf32MmaOperands Tf32MmaOutput.
From Kcert.Analyses.wgmma Require Import WgmmaLayout.
Import ListNotations.
Open Scope Z_scope.

(** ** The documented-derived parameters are admissible *)
Theorem wgmma_documented_admissible : tc_profile_admissible wgmma_tf32_documented_parameters.
Proof. split;[reflexivity|split;[unfold tc_norm_limit;lia|vm_compute;discriminate]]. Qed.

(** ** Admissible profiles of the [wgmma] machine (#583)
    The machine accepts K up to 16384, that is 2048 chained instructions, and
    a guarded output has a norm of at most [16384 * 2^410 = 2^424] units. A
    profile is admissible for the machine when its instruction has eight
    products and its allowances leave headroom at these limits: every
    instruction input of such a chain is inside the guard
    ([native_pairs_chain_error_within_at]). *)
Definition wg_chain_limit : nat := 2048.
Definition wg_norm_limit : Z := 2^424.
Definition wg_profile_admissible params :=
  mma_tf32_inner_dimension params=8%nat /\ tc_headroom_within_at params wg_chain_limit wg_norm_limit.
Theorem wgmma_documented_machine_admissible : wg_profile_admissible wgmma_tf32_documented_parameters.
Proof. split;[reflexivity|split;[unfold wg_norm_limit;lia|vm_compute;discriminate]]. Qed.

(** ** Exact terms *)
Definition wg_term_units s (a b:nat->Z) row col k :=
  tc_units (tf32_rna_word (a (wg_index s row k)))*tc_units (tf32_rna_word (b (wg_index s col k))).
Definition wg_ideal s a b row col := zsum (wg_depth s) (wg_term_units s a b row col).
Definition wg_norm s a b row col := zsum (wg_depth s) (fun k=>Z.abs (wg_term_units s a b row col k)).
(** A native output within the composed budget of the exact dot. *)
Definition wg_output_within params s a b row col (value:Z) := exists units,
  floating_finite_units Binary32 value=Some units /\
  Z.abs (mma_tf32_seed_scale*units-wg_ideal s a b row col)<=
    tc_budget params (wg_steps s*mma_tf32_rounding_allowances params)%nat (wg_norm s a b row col).

Record wg_shape_facts s : Prop := {
  wgs_tile:(wg_tile_n s mod 8=0)%nat /\ (0<wg_tile_n s<=256)%nat;
  wgs_depth:(wg_depth s=wg_steps s*8)%nat;
  wgs_steps:(0<wg_steps s<=2048)%nat}.
Lemma wg_shape_validb_facts : forall s,wg_shape_validb s=true -> wg_shape_facts s.
Proof.
  intros s Valid;unfold wg_shape_validb in Valid;repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[[[[Tile D8] Dpos] Dmax] _] _].
  apply wg_tile_n_validb_spec in Tile;apply Nat.eqb_eq in D8;apply Nat.ltb_lt in Dpos;apply Nat.leb_le in Dmax;unfold wg_depth_limit in Dmax.
  pose proof (Nat.div_mod (wg_depth s) 8 ltac:(lia));constructor;unfold wg_steps;[exact Tile|lia|].
  split;[apply Nat.div_str_pos;lia|apply Nat.Div0.div_le_upper_bound;lia].
Qed.

(** ** Chains over instruction inputs *)
Definition wg_pair plan tile (image_a image_b:nat->Z->Z) m n st : list Z*list Z :=
  (map (fun k=>image_a st (wg_k_address (wg_plan_a plan tile st) m k)) (seq 0 8),
   map (fun k=>image_b st (wg_k_address (wg_plan_b plan tile st) n k)) (seq 0 8)).
Lemma wg_native_chain_pairs : forall native plan tile image_a image_b m n steps seed final,
  wg_native_chain native plan tile image_a image_b m n steps seed final ->
  native_pairs_chain native (map (wg_pair plan tile image_a image_b m n) steps) seed final.
Proof. intros;induction H;cbn;[constructor|econstructor;[exact H|exact IHwg_native_chain]]. Qed.
Lemma wg_restricted_pairs_chain : forall native pairs seed final,
  native_pairs_chain native pairs seed final ->
  Forall (fun pair=>forallb wgmma_tf32_operandb (fst pair) && forallb wgmma_tf32_operandb (snd pair)=true) pairs ->
  native_pairs_chain (wgmma_tf32_restricted native) pairs seed final.
Proof.
  intros native pairs seed final Chain;induction Chain as [|lhs rhs rest seed middle final Native Chain IH];
    intros Operands;[constructor|].
  inversion Operands as [|pair others Here Later];subst.
  econstructor;[split;[exact Native|exact Here]|exact (IH Later)].
Qed.

(** ** One guarded output
    The section takes the depth facts of the instance, not its validity, so
    that it also serves instances deeper than the machine's limit (the
    expanded instance of the split-TF32 machine, #594); the chain and norm
    limits are explicit ([wg_guarded_output_error_within]). *)
Section Output.
Variable s:wg_shape.
Variable plan:wg_plan.
Variables a b:nat->Z.
Variables tile m n:nat.
Variables image_a image_b:nat->Z->Z.
Hypothesis Depth:(wg_depth s=wg_steps s*8)%nat.
Hypothesis LeftValid:tc_words_valid a.
Hypothesis RightValid:tc_words_valid b.
Hypothesis Guard:wg_guardb s a b tile=true.
Hypothesis Row:(m<64)%nat.
Hypothesis Col:(n<wg_tile_n s)%nat.
Hypothesis RowActive:(wg_tile_row s tile+m<wg_rows s)%nat.
Hypothesis ColActive:(wg_tile_col s tile+n<wg_cols s)%nat.
Hypothesis Staged:wg_staged s plan a b tile image_a image_b.
Let row:=(wg_tile_row s tile+m)%nat.
Let col:=(wg_tile_col s tile+n)%nat.

Lemma wg_guard_left : forall k,(k<wg_depth s)%nat -> wg_operand_okb (a (wg_index s row k))=true.
Proof.
  intros k K;unfold wg_guardb in Guard;apply Bool.andb_true_iff in Guard as [Left _].
  rewrite forallb_forall in Left;specialize (Left m ltac:(apply in_seq;lia)).
  apply Nat.ltb_lt in RowActive;rewrite RowActive,forallb_forall in Left;apply Left,in_seq;lia.
Qed.
Lemma wg_guard_right : forall k,(k<wg_depth s)%nat -> wg_operand_okb (b (wg_index s col k))=true.
Proof.
  intros k K;unfold wg_guardb in Guard;apply Bool.andb_true_iff in Guard as [_ Right].
  rewrite forallb_forall in Right;specialize (Right n ltac:(apply in_seq;lia)).
  apply Nat.ltb_lt in ColActive;rewrite ColActive,forallb_forall in Right;apply Right,in_seq;lia.
Qed.
(** A guarded operand rounds to a zero-or-normal TF32 word of at most [2^205] units. *)
Lemma wg_ok_operand : forall raw,floating_raw_valid Binary32 raw -> wg_operand_okb raw=true ->
  wgmma_tf32_operandb (tf32_rna_word raw)=true /\ mma_tf32_operandb (tf32_rna_word raw)=true /\
  Z.abs (tc_units (tf32_rna_word raw))<=2^205.
Proof.
  intros raw Valid Ok;unfold wg_operand_okb in Ok;apply Bool.andb_true_iff in Ok as [Small Normal].
  destruct (tc_small_operand raw Valid Small Normal) as [Op [u [U B]]].
  unfold wgmma_tf32_operandb;rewrite Op,Normal;unfold tc_units;rewrite U;repeat split;assumption.
Qed.
Lemma wg_step_words : forall st,(st<wg_steps s)%nat ->
  wg_pair plan tile image_a image_b m n st=
  (map (fun k=>tf32_rna_word (a (wg_index s row (8*st+k)))) (seq 0 8),
   map (fun k=>tf32_rna_word (b (wg_index s col (8*st+k)))) (seq 0 8)).
Proof.
  intros st St;destruct (Staged st St) as [Sa Sb];unfold wg_pair;f_equal;apply map_ext_in;intros k Hk;apply in_seq in Hk.
  - rewrite Sa by lia;unfold wg_a_word;apply Nat.ltb_lt in RowActive;rewrite RowActive;reflexivity.
  - rewrite Sb by lia;unfold wg_b_word;apply Nat.ltb_lt in ColActive;rewrite ColActive;reflexivity.
Qed.
Lemma wg_step_terms : forall st k,(st<wg_steps s)%nat -> (k<8)%nat -> (8*st+k<wg_depth s)%nat.
Proof. intros st k St K;rewrite Depth;lia. Qed.
Lemma wg_pair_operands : forall st,(st<wg_steps s)%nat ->
  forallb wgmma_tf32_operandb (fst (wg_pair plan tile image_a image_b m n st)) &&
  forallb wgmma_tf32_operandb (snd (wg_pair plan tile image_a image_b m n st))=true.
Proof.
  intros st St;rewrite wg_step_words by exact St;cbn [fst snd].
  apply Bool.andb_true_iff;split;apply forallb_forall;intros x Hx;apply in_map_iff in Hx as [k [E Hk]];subst x;
    apply in_seq in Hk;apply wg_ok_operand;
    [apply LeftValid|apply wg_guard_left;apply wg_step_terms;lia|apply RightValid|apply wg_guard_right;apply wg_step_terms;lia].
Qed.
Lemma wg_pair_products : forall st,(st<wg_steps s)%nat ->
  mma_tf32_products (fst (wg_pair plan tile image_a image_b m n st)) (snd (wg_pair plan tile image_a image_b m n st))=
  Some (map (fun k=>wg_term_units s a b row col (st*8+k)) (seq 0 8)).
Proof.
  intros st St;rewrite wg_step_words by exact St;cbn [fst snd].
  rewrite (tc_products_map (fun k=>tf32_rna_word (a (wg_index s row (8*st+k)))) (fun k=>tf32_rna_word (b (wg_index s col (8*st+k))))).
  - f_equal;apply map_ext_in;intros k Hk;unfold wg_term_units;replace (st*8+k)%nat with (8*st+k)%nat by lia;reflexivity.
  - intros k Hk;apply in_seq in Hk;split;apply wg_ok_operand;
      [apply LeftValid|apply wg_guard_left;apply wg_step_terms;lia|apply RightValid|apply wg_guard_right;apply wg_step_terms;lia].
Qed.
Definition wg_step_terms_list count :=
  concat (map (fun st=>map (fun k=>wg_term_units s a b row col (st*8+k)) (seq 0 8)) (seq 0 count)).
Lemma wg_chain_products_steps : forall count,(count<=wg_steps s)%nat ->
  mma_tf32_chain_products (map (wg_pair plan tile image_a image_b m n) (seq 0 count))=Some (wg_step_terms_list count).
Proof.
  intros count;induction count;intros Bound;[reflexivity|].
  unfold wg_step_terms_list;rewrite seq_S,!map_app,concat_app.
  apply mma_tf32_chain_products_app;[apply IHcount;lia|].
  pose proof (wg_pair_products count ltac:(lia)) as P;cbn [map];rewrite Nat.add_0_l.
  destruct (wg_pair plan tile image_a image_b m n count) as [l r] eqn:E;cbn [fst snd] in P.
  rewrite mma_tf32_chain_products_cons;rewrite P;cbn [mma_tf32_chain_products];rewrite app_nil_r;reflexivity.
Qed.
Lemma wg_sum_identity : mma_tf32_sum (wg_step_terms_list (wg_steps s))=wg_ideal s a b row col.
Proof.
  unfold wg_step_terms_list,wg_ideal;rewrite mma_tf32_sum_concat,Depth,zsum_mul.
  apply zsum_ext;intros;rewrite mma_tf32_sum_map;reflexivity.
Qed.
Lemma wg_abs_identity : mma_tf32_abs_sum (wg_step_terms_list (wg_steps s))=wg_norm s a b row col.
Proof.
  unfold wg_step_terms_list,wg_norm;rewrite mma_tf32_abs_sum_concat,Depth,zsum_mul.
  apply zsum_ext;intros;rewrite mma_tf32_abs_sum_map;reflexivity.
Qed.
Lemma wg_term_bound : forall k,(k<wg_depth s)%nat -> Z.abs (wg_term_units s a b row col k)<=2^410.
Proof.
  intros k K;unfold wg_term_units;rewrite Z.abs_mul.
  destruct (wg_ok_operand _ (LeftValid _) (wg_guard_left k K)) as [_ [_ Ba]].
  destruct (wg_ok_operand _ (RightValid _) (wg_guard_right k K)) as [_ [_ Bb]].
  change (2^410) with (2^205*2^205);apply Z.mul_le_mono_nonneg;lia.
Qed.
Lemma wg_norm_bound : wg_norm s a b row col<=Z.of_nat (wg_depth s)*2^410.
Proof.
  unfold wg_norm.
  assert (Each:zsum (wg_depth s) (fun k=>Z.abs (wg_term_units s a b row col k))<=zsum (wg_depth s) (fun _=>2^410)).
  { apply zsum_le;intros k K;apply wg_term_bound;exact K. }
  assert (Const:forall count,zsum count (fun _=>2^410)=Z.of_nat count*2^410).
  { induction count;[reflexivity|rewrite zsum_succ,IHcount;lia]. }
  rewrite Const in Each;exact Each.
Qed.

(** The chain of a guarded output, for any limits the profile has headroom for. *)
Theorem wg_guarded_output_error_within : forall params (chain:nat) (norm:Z),
  mma_tf32_inner_dimension params=8%nat -> tc_headroom_within_at params chain norm ->
  (wg_steps s<=chain)%nat -> Z.of_nat (wg_depth s)*2^410<=norm -> forall native value,
  wgmma_tf32_numerical_conformance params native ->
  wg_native_chain native plan tile image_a image_b m n (seq 0 (wg_steps s)) 0 value ->
  wg_output_within params s a b row col value.
Proof.
  intros params chain norm Inner Within Steps NormLimit native value Conforming Chain.
  pose proof (wg_native_chain_pairs _ _ _ _ _ _ _ _ _ _ Chain) as Pairs.
  assert (Operands:Forall (fun pair=>forallb wgmma_tf32_operandb (fst pair) && forallb wgmma_tf32_operandb (snd pair)=true)
    (map (wg_pair plan tile image_a image_b m n) (seq 0 (wg_steps s)))).
  { apply Forall_forall;intros pair Hp;apply in_map_iff in Hp as [st [E Hst]];subst pair;apply in_seq in Hst.
    apply wg_pair_operands;lia. }
  pose proof (wg_restricted_pairs_chain _ _ _ _ Pairs Operands) as Restricted.
  assert (Lengths:Forall (fun pair=>List.length (fst pair)=8%nat) (map (wg_pair plan tile image_a image_b m n) (seq 0 (wg_steps s)))).
  { apply Forall_forall;intros pair Hp;apply in_map_iff in Hp as [st [E _]];subst pair;unfold wg_pair;cbn [fst];rewrite length_map,length_seq;reflexivity. }
  destruct (native_pairs_chain_error_within_at params Inner _ _ Within (wgmma_tf32_restricted native) _ value _
    (wgmma_tf32_restricted_conformance params native Conforming) Restricted Lengths
    (wg_chain_products_steps (wg_steps s) ltac:(lia))
    ltac:(rewrite length_map,length_seq;lia)
    ltac:(rewrite wg_abs_identity;pose proof wg_norm_bound;lia)) as [units [Units Bound]].
  exists units;split;[exact Units|].
  rewrite wg_sum_identity,wg_abs_identity,length_map,length_seq in Bound;exact Bound.
Qed.
End Output.

(** The machine's own limits: K up to 16384 (2048 instructions, norm [2^424]). *)
Theorem wg_guarded_output_error_at : forall s plan a b tile m n image_a image_b,
  wg_shape_validb s=true -> tc_words_valid a -> tc_words_valid b -> wg_guardb s a b tile=true ->
  (m<64)%nat -> (n<wg_tile_n s)%nat -> (wg_tile_row s tile+m<wg_rows s)%nat -> (wg_tile_col s tile+n<wg_cols s)%nat ->
  wg_staged s plan a b tile image_a image_b ->
  forall params,wg_profile_admissible params -> forall native value,
  wgmma_tf32_numerical_conformance params native ->
  wg_native_chain native plan tile image_a image_b m n (seq 0 (wg_steps s)) 0 value ->
  wg_output_within params s a b (wg_tile_row s tile+m) (wg_tile_col s tile+n) value.
Proof.
  intros s plan a b tile m n image_a image_b ShapeValid Av Bv Guard Row Col RowActive ColActive Staged
    params [Inner Within] native value Conforming Chain.
  pose proof (wg_shape_validb_facts s ShapeValid) as Shape.
  pose proof (wgs_depth _ Shape) as D;pose proof (wgs_steps _ Shape).
  assert (NormLe:Z.of_nat (wg_depth s)*2^410<=wg_norm_limit).
  { unfold wg_norm_limit;rewrite D;change (2^424) with (16384*2^410).
    assert (Z.of_nat (wg_steps s*8)<=16384) by lia;lia. }
  exact (wg_guarded_output_error_within s plan a b tile m n image_a image_b D Av Bv Guard Row Col RowActive ColActive Staged
    params wg_chain_limit wg_norm_limit Inner Within ltac:(unfold wg_chain_limit;lia) NormLe native value Conforming Chain).
Qed.

(** ** Tiles and runs *)
Lemma wg_shape_tile_valid : forall s,wg_shape_validb s=true -> wg_tile_n_validb (wg_tile_n s)=true.
Proof. intros s H;unfold wg_shape_validb in H;repeat rewrite Bool.andb_true_iff in H;tauto. Qed.

(** Every value a warpgroup may publish is related to its exact dot or is
    the declared source chain, as the guard selects. *)
Theorem wg_tile_values_related_at : forall params,wg_profile_admissible params ->
  forall native s plan a b tile image_a image_b value t i,
  wg_shape_validb s=true -> tc_words_valid a -> tc_words_valid b ->
  wgmma_tf32_numerical_conformance params native ->
  wg_staged s plan a b tile image_a image_b ->
  wg_tile_values native s plan a b tile image_a image_b value ->
  (t<128)%nat -> (i<wg_d_registers (wg_tile_n s))%nat ->
  (wg_tile_row s tile+wg_d_row t i<wg_rows s)%nat -> (wg_tile_col s tile+wg_d_col t i<wg_cols s)%nat ->
  if wg_guardb s a b tile then
    wg_output_within params s a b (wg_tile_row s tile+wg_d_row t i) (wg_tile_col s tile+wg_d_col t i) (value t i)
  else value t i=wg_source_value s a b (wg_tile_row s tile+wg_d_row t i) (wg_tile_col s tile+wg_d_col t i).
Proof.
  intros params Admissible native s plan a b tile image_a image_b value t i ShapeValid Av Bv Conforming Staged Values T I R C.
  pose proof (Values t i T I R C) as V.
  destruct (wg_guardb s a b tile) eqn:G;[|exact V].
  destruct (wg_d_fragment_in_tile _ (wg_shape_tile_valid s ShapeValid) t i T I) as [Rm Cn].
  exact (wg_guarded_output_error_at s plan a b tile (wg_d_row t i) (wg_d_col t i) image_a image_b
    ShapeValid Av Bv G Rm Cn R C Staged params Admissible native (value t i) Conforming V).
Qed.

(** The outputs of one tile: each in-range output once, from one thread register. *)
Lemma wg_tile_outputs_in : forall s tile value index word,In (index,word) (wg_tile_outputs s tile value) ->
  exists t i,(t<128)%nat /\ (i<wg_d_registers (wg_tile_n s))%nat /\
    (wg_tile_row s tile+wg_d_row t i<wg_rows s)%nat /\ (wg_tile_col s tile+wg_d_col t i<wg_cols s)%nat /\
    index=wg_output_index s (wg_tile_row s tile+wg_d_row t i) (wg_tile_col s tile+wg_d_col t i) /\ word=value t i.
Proof.
  intros s tile value index word H;unfold wg_tile_outputs in H.
  apply in_flat_map in H as [t [Ht H]];apply in_flat_map in H as [i [Hi H]];apply in_seq in Ht,Hi.
  destruct (Nat.ltb _ _ && Nat.ltb _ _) eqn:E;[|contradiction].
  apply Bool.andb_true_iff in E as [Er Ec];apply Nat.ltb_lt in Er,Ec.
  destruct H as [H|[]];inversion H;subst;exists t,i;repeat split;try lia;reflexivity.
Qed.
Lemma wg_output_index_injective : forall s row1 col1 row2 col2,(col1<wg_cols s)%nat -> (col2<wg_cols s)%nat ->
  wg_output_index s row1 col1=wg_output_index s row2 col2 -> row1=row2 /\ col1=col2.
Proof.
  intros s row1 col1 row2 col2 C1 C2 E;unfold wg_output_index in E.
  assert (Q1:((row1*wg_cols s+col1)/wg_cols s=row1)%nat) by
    (rewrite Nat.div_add_l by lia;rewrite Nat.div_small by lia;lia).
  assert (Q2:((row2*wg_cols s+col2)/wg_cols s=row2)%nat) by
    (rewrite Nat.div_add_l by lia;rewrite Nat.div_small by lia;lia).
  rewrite E in Q1;assert (Rows:row1=row2) by lia;subst row2;split;[reflexivity|lia].
Qed.
(** Two thread registers of a tile never publish the same output index. *)
Theorem wg_tile_output_once : forall s tile t i t' i',wg_shape_validb s=true ->
  (t<128)%nat -> (t'<128)%nat -> (i<wg_d_registers (wg_tile_n s))%nat -> (i'<wg_d_registers (wg_tile_n s))%nat ->
  (wg_tile_col s tile+wg_d_col t i<wg_cols s)%nat -> (wg_tile_col s tile+wg_d_col t' i'<wg_cols s)%nat ->
  wg_output_index s (wg_tile_row s tile+wg_d_row t i) (wg_tile_col s tile+wg_d_col t i)=
  wg_output_index s (wg_tile_row s tile+wg_d_row t' i') (wg_tile_col s tile+wg_d_col t' i') -> t=t' /\ i=i'.
Proof.
  intros s tile t i t' i' ShapeValid T T' I I' C C' E.
  destruct (wg_output_index_injective s _ _ _ _ C C' E) as [Er Ec].
  apply wg_d_fragment_injective;[exact T|exact T'|lia|lia].
Qed.
(** Every in-range output of a tile is published by the warpgroup. *)
Theorem wg_tile_output_complete : forall s tile value m n,wg_shape_validb s=true ->
  (m<64)%nat -> (n<wg_tile_n s)%nat -> (wg_tile_row s tile+m<wg_rows s)%nat -> (wg_tile_col s tile+n<wg_cols s)%nat ->
  exists t i,(t<128)%nat /\ (i<wg_d_registers (wg_tile_n s))%nat /\ wg_d_row t i=m /\ wg_d_col t i=n /\
    In (wg_output_index s (wg_tile_row s tile+m) (wg_tile_col s tile+n),value t i) (wg_tile_outputs s tile value).
Proof.
  intros s tile value m n ShapeValid M N R C.
  destruct (wg_d_owned_once _ (wg_shape_tile_valid s ShapeValid) m n M N) as [t [i [T [I [Er [Ec _]]]]]].
  exists t,i;repeat split;try assumption.
  unfold wg_tile_outputs;apply in_flat_map;exists t;split;[apply in_seq;lia|].
  apply in_flat_map;exists i;split;[apply in_seq;lia|].
  rewrite Er,Ec;apply Nat.ltb_lt in R,C;rewrite R,C;left;reflexivity.
Qed.

Definition wg_output_related params s a b row col (word:Z) :=
  word=wg_source_value s a b row col \/ wg_output_within params s a b row col word.
Definition wg_published_related params s a b index word := exists row col,
  (row<wg_rows s)%nat /\ (col<wg_cols s)%nat /\ index=wg_output_index s row col /\
  wg_output_related params s a b row col word.

(** Every output published by a run is related to its exact dot or is its source word. *)
Theorem wg_run_outputs_related_at : forall params,wg_profile_admissible params ->
  forall native s plan grid a b actions state final,
  wg_shape_validb s=true -> tc_words_valid a -> tc_words_valid b ->
  wgmma_tf32_numerical_conformance params native ->
  (forall index word,In (index,word) (wg_log state) -> wg_published_related params s a b index word) ->
  wg_run native s plan grid a b actions state final ->
  forall index word,In (index,word) (wg_log final) -> wg_published_related params s a b index word.
Proof.
  intros params Admissible native s plan grid a b actions state final ShapeValid Av Bv Conforming Prior Run.
  induction Run as [state|action actions state middle final Step Run IH];[exact Prior|apply IH].
  destruct Step as [bid state image_a image_b value Bid tile Tile Staged Values].
  intros index word In;cbn [wg_log] in In;apply in_app_or in In as [New|Old];[|exact (Prior index word Old)].
  apply in_rev in New;destruct (wg_tile_outputs_in _ _ _ _ _ New) as [t [i [T [I [R [C [E W]]]]]]].
  subst index word;do 2 eexists;split;[exact R|split;[exact C|split;[reflexivity|]]].
  pose proof (wg_tile_values_related_at params Admissible native s plan a b tile image_a image_b value t i
    ShapeValid Av Bv Conforming Staged Values T I R C) as Related.
  destruct (wg_guardb s a b tile);[right|left];exact Related.
Qed.
Theorem wg_initial_run_outputs_related_at : forall params,wg_profile_admissible params ->
  forall native s plan grid a b actions final,
  wg_shape_validb s=true -> tc_words_valid a -> tc_words_valid b ->
  wgmma_tf32_numerical_conformance params native ->
  wg_run native s plan grid a b actions wg_initial final ->
  forall index word,In (index,word) (wg_log final) -> wg_published_related params s a b index word.
Proof.
  intros params Admissible native s plan grid a b actions final ShapeValid Av Bv Conforming Run.
  exact (wg_run_outputs_related_at params Admissible native s plan grid a b actions wg_initial final
    ShapeValid Av Bv Conforming (fun index word In=>False_ind _ In) Run).
Qed.

(** ** Documented-derived instance (validated on H100, #588) *)
Theorem wg_tile_values_related_documented : forall native s plan a b tile image_a image_b value t i,
  wg_shape_validb s=true -> tc_words_valid a -> tc_words_valid b ->
  h100_wgmma_tf32_documented_conformance native ->
  wg_staged s plan a b tile image_a image_b ->
  wg_tile_values native s plan a b tile image_a image_b value ->
  (t<128)%nat -> (i<wg_d_registers (wg_tile_n s))%nat ->
  (wg_tile_row s tile+wg_d_row t i<wg_rows s)%nat -> (wg_tile_col s tile+wg_d_col t i<wg_cols s)%nat ->
  if wg_guardb s a b tile then
    wg_output_within wgmma_tf32_documented_parameters s a b
      (wg_tile_row s tile+wg_d_row t i) (wg_tile_col s tile+wg_d_col t i) (value t i)
  else value t i=wg_source_value s a b (wg_tile_row s tile+wg_d_row t i) (wg_tile_col s tile+wg_d_col t i).
Proof. exact (wg_tile_values_related_at _ wgmma_documented_machine_admissible). Qed.
Theorem wg_initial_run_outputs_related_documented : forall native s plan grid a b actions final,
  wg_shape_validb s=true -> tc_words_valid a -> tc_words_valid b ->
  h100_wgmma_tf32_documented_conformance native ->
  wg_run native s plan grid a b actions wg_initial final ->
  forall index word,In (index,word) (wg_log final) ->
    wg_published_related wgmma_tf32_documented_parameters s a b index word.
Proof. exact (wg_initial_run_outputs_related_at _ wgmma_documented_machine_admissible). Qed.

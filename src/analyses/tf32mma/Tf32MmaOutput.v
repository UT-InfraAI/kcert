(** One guarded output of the native machine. Under the device premise, the
    chained instructions of an active output return a finite word within
    [10*steps] allowances of the exact sum of the declared source terms. The
    terms are the products of [tf32-rna/v1]-rounded weights and inputs in the
    source order [t = ic*KW + k]. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaTerms Tf32MmaChain Tf32MmaOperands.
Import ListNotations.
Open Scope Z_scope.

Definition tc_units raw := match floating_finite_units Binary32 raw with Some u=>u | None=>0 end.
Definition tc_weight_word s (w:nat->Z) oc t := tf32_rna_word (w (oc*tc_terms s+t)%nat).
Definition tc_input_word s (x:nat->Z) b j t :=
  tf32_rna_word (x (tc_input_index s b (t/tc_kernel s) (j+t mod tc_kernel s))).
Definition tc_term_units s w x b oc j t := tc_units (tc_weight_word s w oc t)*tc_units (tc_input_word s x b j t).
Definition tc_ideal s w x b oc j := zsum (tc_terms s) (tc_term_units s w x b oc j).
Definition tc_norm s w x b oc j := zsum (tc_terms s) (fun t=>Z.abs (tc_term_units s w x b oc j t)).
Definition tc_words_valid (words:nat->Z) := forall i,floating_raw_valid Binary32 (words i).
(** The no-subnormal input premise on a word function (Kcert.Spec.problem.ValuePremise.normal_premise_wordb):
    the [mma.sync] premise says nothing about subnormal operands. *)
Definition tc_words_normal (words:nat->Z) := forall i,mma_tf32_not_subnormalb (words i)=true.
(** The split-normal input premise on a word function (ValuePremise.split_normal_premise_wordb): zero or
    [|x| >= 2^-103], so that both split-TF32 words are zero or normal. *)
Definition sw_words_split_normal (words:nat->Z) := forall i,split_normal_premise_wordb (words i)=true.

(** Shape facts. *)
Record tc_shape_facts s : Prop := {
  tcs_oc16:(tc_out_channels s=16*tc_warps s)%nat;
  tcs_warps:(0<tc_warps s)%nat;
  tcs_ic8:(tc_in_channels s=8*tc_channel_blocks s)%nat;
  tcs_blocks:(0<tc_channel_blocks s)%nat;
  tcs_kernel:(0<tc_kernel s<=5)%nat;
  tcs_length:(tc_kernel s<=tc_length s)%nat;
  tcs_tile:tc_tile s=64%nat;
  tcs_terms:(tc_terms s<=4096)%nat;
  tcs_oc_max:(tc_out_channels s<=512)%nat}.
Lemma tc_shape_validb_facts : forall s,tc_shape_validb s=true -> tc_shape_facts s.
Proof.
  intros s Valid;unfold tc_shape_validb in Valid;repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[[[[[[[[O16 Opos] Omax] I8] Ipos] Kpos] Kmax] Klen] Tile] Terms].
  apply Nat.eqb_eq in O16,I8,Tile;apply Nat.ltb_lt in Opos,Ipos,Kpos;apply Nat.leb_le in Kmax,Klen,Terms,Omax.
  unfold tc_warps,tc_channel_blocks,tc_terms.
  pose proof (Nat.div_mod (tc_out_channels s) 16 ltac:(lia));pose proof (Nat.div_mod (tc_in_channels s) 8 ltac:(lia)).
  constructor;unfold tc_warps,tc_channel_blocks,tc_terms;try lia.
Qed.
Lemma tc_steps_terms : forall s,tc_shape_facts s -> (tc_steps s*8=tc_terms s)%nat.
Proof. intros s F;unfold tc_steps,tc_terms;rewrite (tcs_ic8 _ F);lia. Qed.

Lemma tc_finite_units : forall raw,floating_finiteb raw=true ->
  floating_finite_units Binary32 raw=Some (tc_units raw).
Proof.
  intros raw Fin;unfold floating_finiteb in Fin;apply Bool.andb_true_iff in Fin as [V C].
  unfold tc_units;rewrite (floating_finite_units_ieee Binary32 eq_refl),V.
  destruct (floating_exponent (floating_unpack Binary32 raw)=?floating_exponent_capacity Binary32-1) eqn:E;[|reflexivity].
  exfalso;apply Z.eqb_eq in E.
  destruct (Z.eq_dec (floating_fraction (floating_unpack Binary32 raw)) 0) as [F|F].
  - rewrite (proj2 (floating_class_infinity _ _) (conj E F)) in C;discriminate.
  - rewrite (proj2 (floating_class_nan _ _) (conj E F)) in C;discriminate.
Qed.
Lemma tc_operand_units : forall raw,mma_tf32_operandb raw=true ->
  floating_finite_units Binary32 raw=Some (tc_units raw).
Proof.
  intros raw Op;unfold mma_tf32_operandb in Op;repeat rewrite Bool.andb_true_iff in Op.
  apply tc_finite_units;apply Op.
Qed.
(** The rounding of a guarded word has finite units, whatever its class. *)
Lemma tc_small_word_units : forall raw,floating_raw_valid Binary32 raw -> tc_smallb raw=true ->
  floating_finite_units Binary32 (tf32_rna_word raw)=Some (tc_units (tf32_rna_word raw)).
Proof.
  intros raw Valid Small;destruct (tc_small_finite raw Valid Small) as [F _].
  apply Bool.andb_true_iff in F as [_ F];exact (tc_finite_units _ F).
Qed.

(** The chain over step indices is a chain over the instruction inputs. *)
Definition tc_pair s w x b n0 wp q row col st :=
  (tc_left_words s w wp st row,tc_right_words s x b n0 st q col).
Lemma tc_native_chain_pairs : forall native s w x b n0 wp q row col steps seed final,
  (row<16)%nat -> (col<8)%nat ->
  tc_native_chain native s w x b n0 wp q row col steps seed final ->
  native_pairs_chain native (map (tc_pair s w x b n0 wp q row col) steps) seed final.
Proof.
  intros native s w x b n0 wp q row col steps seed final Row Col Chain.
  induction Chain;cbn;[constructor|].
  econstructor;[|exact IHChain].
  rewrite <-(tc_step_input_exact s w x b n0 wp st q seed row col Row Col);exact H.
Qed.

Lemma tc_products_map : forall (left right:nat->Z) (cs:list nat),
  (forall c,In c cs -> mma_tf32_operandb (left c)=true /\ mma_tf32_operandb (right c)=true) ->
  mma_tf32_products (map left cs) (map right cs)=Some (map (fun c=>tc_units (left c)*tc_units (right c)) cs).
Proof.
  intros left right cs Ops;induction cs as [|c cs IH];[reflexivity|].
  cbn [map];rewrite mma_tf32_products_cons.
  destruct (Ops c (or_introl eq_refl)) as [L R];rewrite L,R;cbn [andb].
  rewrite (tc_operand_units _ L),(tc_operand_units _ R).
  rewrite IH by (intros;apply Ops;right;assumption);reflexivity.
Qed.

(** The A100 instances below are checked by conversion against the profile theorems; the
    budget recursion is compared by its arguments, never unfolded (#561). *)
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].
Section Output.
Variable s:tc_shape.
Variables w x:nat->Z.
Variables b n0 wp row p:nat.
Hypothesis ShapeValid:tc_shape_validb s=true.
Let Shape:=tc_shape_validb_facts s ShapeValid.
Hypothesis WeightsValid:tc_words_valid w.
Hypothesis InputsValid:tc_words_valid x.
Hypothesis Guard:tc_guardb s w x b n0=true.
Hypothesis Warp:(wp<tc_warps s)%nat.
Hypothesis Row:(row<16)%nat.
Hypothesis Position:(p<tc_tile s)%nat.
Hypothesis Active:(n0+p<tc_out_length s)%nat.
Let oc:=(16*wp+row)%nat.
Let j:=(n0+p)%nat.
Let q:=(p/8)%nat.
Let col:=(p mod 8)%nat.

Lemma tc_guard_weights_ok : forall index,(index<tc_out_channels s*tc_terms s)%nat -> tc_okb (w index)=true.
Proof.
  intros index Bound;unfold tc_guardb in Guard;apply Bool.andb_true_iff in Guard as [Weights _].
  rewrite forallb_forall in Weights;apply Weights,in_seq;lia.
Qed.
Lemma tc_guard_inputs_ok : forall ic position,(ic<tc_in_channels s)%nat -> (position<tc_window s)%nat ->
  (n0+position<tc_length s)%nat -> tc_okb (x (tc_input_index s b ic (n0+position)))=true.
Proof.
  intros ic position Ic Pos Len;unfold tc_guardb in Guard;apply Bool.andb_true_iff in Guard as [_ Inputs].
  rewrite forallb_forall in Inputs;specialize (Inputs ic ltac:(apply in_seq;lia)).
  rewrite forallb_forall in Inputs;specialize (Inputs position ltac:(apply in_seq;lia)).
  apply Nat.ltb_lt in Len;rewrite Len in Inputs;exact Inputs.
Qed.
Lemma tc_guard_weights : forall index,(index<tc_out_channels s*tc_terms s)%nat -> tc_smallb (w index)=true.
Proof. intros index Bound;pose proof (tc_guard_weights_ok index Bound) as Ok;apply Bool.andb_true_iff in Ok;tauto. Qed.
Lemma tc_guard_inputs : forall ic position,(ic<tc_in_channels s)%nat -> (position<tc_window s)%nat ->
  (n0+position<tc_length s)%nat -> tc_smallb (x (tc_input_index s b ic (n0+position)))=true.
Proof. intros ic position Ic Pos Len;pose proof (tc_guard_inputs_ok ic position Ic Pos Len) as Ok;apply Bool.andb_true_iff in Ok;tauto. Qed.

Lemma tc_q_col : (q*8+col=p)%nat.
Proof. unfold q,col;pose proof (Nat.div_mod p 8 ltac:(lia));lia. Qed.
Lemma tc_col_bound : (col<8)%nat.
Proof. unfold col;apply Nat.mod_upper_bound;lia. Qed.

(** Channel and tap of every step column are in range. *)
Lemma tc_step_ranges : forall st c,(st<tc_steps s)%nat -> (c<8)%nat ->
  (tc_step_channel s st c<tc_in_channels s)%nat /\ (tc_step_tap s st<tc_kernel s)%nat.
Proof.
  intros st c St C;unfold tc_step_channel,tc_step_tap,tc_steps in *.
  pose proof (tcs_ic8 _ Shape);pose proof (tcs_blocks _ Shape).
  pose proof (Nat.mod_upper_bound st (tc_channel_blocks s) ltac:(lia)).
  split;[lia|apply Nat.Div0.div_lt_upper_bound;lia].
Qed.
Definition tc_pair_term ic k :=
  tc_units (tf32_rna_word (w (tc_weight_index s oc ic k)))*
  tc_units (tf32_rna_word (x (tc_input_index s b ic (j+k)))).

Lemma tc_left_word_ok : forall st c,(st<tc_steps s)%nat -> (c<8)%nat ->
  tc_okb (w (tc_weight_index s oc (tc_step_channel s st c) (tc_step_tap s st)))=true.
Proof.
  intros st c St C;destruct (tc_step_ranges st c St C) as [Ic K].
  apply tc_guard_weights_ok;unfold tc_weight_index,Tf32MmaContraction.tc_term,tc_terms,oc.
  pose proof (tcs_oc16 _ Shape).
  assert (Hoc:(16*wp+row<tc_out_channels s)%nat) by lia.
  assert (Ht:(tc_step_channel s st c*tc_kernel s+tc_step_tap s st<tc_in_channels s*tc_kernel s)%nat) by nia.
  nia.
Qed.
Lemma tc_left_word_small : forall st c,(st<tc_steps s)%nat -> (c<8)%nat ->
  tc_smallb (w (tc_weight_index s oc (tc_step_channel s st c) (tc_step_tap s st)))=true.
Proof. intros st c St C;pose proof (tc_left_word_ok st c St C) as Ok;apply Bool.andb_true_iff in Ok;tauto. Qed.
Lemma tc_right_word_value : forall st c,(st<tc_steps s)%nat -> (c<8)%nat ->
  tc_staged s x b n0 (tc_step_channel s st c) (q*8+col+tc_step_tap s st)=
  tf32_rna_word (x (tc_input_index s b (tc_step_channel s st c) (j+tc_step_tap s st))) /\
  tc_okb (x (tc_input_index s b (tc_step_channel s st c) (j+tc_step_tap s st)))=true.
Proof.
  intros st c St C;destruct (tc_step_ranges st c St C) as [Ic K].
  pose proof tc_q_col as QC;pose proof (tcs_kernel _ Shape);pose proof (tcs_tile _ Shape);pose proof (tcs_length _ Shape).
  unfold tc_out_length in Active;unfold j.
  assert (Len:(n0+(q*8+col+tc_step_tap s st)<tc_length s)%nat) by lia.
  unfold tc_staged;apply Nat.ltb_lt in Len as L;rewrite L.
  replace (n0+(q*8+col+tc_step_tap s st))%nat with (n0+p+tc_step_tap s st)%nat by lia.
  split;[reflexivity|].
  replace (n0+p+tc_step_tap s st)%nat with (n0+(p+tc_step_tap s st))%nat by lia.
  apply tc_guard_inputs_ok;unfold tc_window;lia.
Qed.

Lemma tc_pair_products : forall st,(st<tc_steps s)%nat ->
  mma_tf32_products (fst (tc_pair s w x b n0 wp q row col st)) (snd (tc_pair s w x b n0 wp q row col st))=
  Some (map (fun c=>tc_pair_term (tc_step_channel s st c) (tc_step_tap s st)) (seq 0 8)).
Proof.
  intros st St;cbn [fst snd tc_pair];unfold tc_left_words,tc_right_words.
  rewrite tc_products_map.
  - f_equal;apply map_ext_in;intros c Hc;apply in_seq in Hc.
    destruct (tc_right_word_value st c St ltac:(lia)) as [Value _].
    unfold tc_pair_term;rewrite Value;reflexivity.
  - intros c Hc;apply in_seq in Hc;split.
    + pose proof (tc_left_word_ok st c St ltac:(lia)) as Ok;apply Bool.andb_true_iff in Ok as [Small Normal].
      apply tc_small_operand_raw;[apply WeightsValid|exact Small|exact Normal].
    + destruct (tc_right_word_value st c St ltac:(lia)) as [Value Ok];rewrite Value.
      apply Bool.andb_true_iff in Ok as [Small Normal].
      apply tc_small_operand_raw;[apply InputsValid|exact Small|exact Normal].
Qed.
Lemma tc_chain_products_steps : forall count,(count<=tc_steps s)%nat ->
  mma_tf32_chain_products (map (tc_pair s w x b n0 wp q row col) (seq 0 count))=
  Some (concat (map (fun st=>map (fun c=>tc_pair_term (tc_step_channel s st c) (tc_step_tap s st)) (seq 0 8)) (seq 0 count))).
Proof.
  intros count;induction count;intros Bound;[reflexivity|].
  rewrite seq_S,!map_app,concat_app.
  apply mma_tf32_chain_products_app;[apply IHcount;lia|].
  pose proof (tc_pair_products count ltac:(lia)) as P;cbn [map];rewrite Nat.add_0_l.
  destruct (tc_pair s w x b n0 wp q row col count) as [l r] eqn:E;cbn [fst snd] in P.
  rewrite mma_tf32_chain_products_cons;rewrite P;cbn [mma_tf32_chain_products];rewrite app_nil_r;reflexivity.
Qed.

Lemma tc_pair_term_bound : forall ic k,(ic<tc_in_channels s)%nat -> (k<tc_kernel s)%nat -> Z.abs (tc_pair_term ic k)<=2^410.
Proof.
  intros ic k Ic K;unfold tc_pair_term.
  assert (Ws:tc_smallb (w (tc_weight_index s oc ic k))=true).
  { apply tc_guard_weights;unfold tc_weight_index,Tf32MmaContraction.tc_term,tc_terms,oc;pose proof (tcs_oc16 _ Shape).
    assert ((ic*tc_kernel s+k<tc_in_channels s*tc_kernel s)%nat) by nia;nia. }
  assert (Xs:tc_smallb (x (tc_input_index s b ic (j+k)))=true).
  { pose proof (tcs_kernel _ Shape);pose proof (tcs_tile _ Shape);pose proof (tcs_length _ Shape);unfold tc_out_length in Active;unfold j.
    replace (n0+p+k)%nat with (n0+(p+k))%nat by lia;apply tc_guard_inputs;unfold tc_window;lia. }
  destruct (tc_small_units _ (WeightsValid _) Ws) as [uw [Uw Bw]].
  destruct (tc_small_units _ (InputsValid _) Xs) as [ux [Ux Bx]].
  unfold tc_units;rewrite Uw,Ux;rewrite Z.abs_mul.
  change (2^410) with (2^205*2^205);apply Z.mul_le_mono_nonneg;lia.
Qed.

(** The term order identity: instruction order and source order agree. *)
Lemma tc_term_identity : forall t,(t<tc_terms s)%nat ->
  tc_term_units s w x b oc j t=tc_pair_term (t/tc_kernel s) (t mod tc_kernel s).
Proof.
  intros t T;unfold tc_term_units,tc_pair_term,tc_weight_word,tc_input_word,tc_weight_index,Tf32MmaContraction.tc_term.
  pose proof (tcs_kernel _ Shape);pose proof (Nat.div_mod t (tc_kernel s) ltac:(lia)).
  repeat f_equal;lia.
Qed.
Definition tc_step_terms :=
  concat (map (fun st=>map (fun c=>tc_pair_term (tc_step_channel s st c) (tc_step_tap s st)) (seq 0 8)) (seq 0 (tc_steps s))).
Lemma tc_sum_identity : mma_tf32_sum tc_step_terms=tc_ideal s w x b oc j.
Proof.
  unfold tc_step_terms;rewrite mma_tf32_sum_concat;unfold tc_ideal.
  transitivity (zsum (tc_steps s) (fun st=>zsum 8 (fun c=>tc_pair_term (tc_step_channel s st c) (tc_step_tap s st)))).
  { apply zsum_ext;intros;rewrite mma_tf32_sum_map;reflexivity. }
  rewrite (tc_steps_sum s tc_pair_term ShapeValid).
  apply zsum_ext;intros t T;symmetry;apply tc_term_identity;exact T.
Qed.
Lemma tc_abs_identity : mma_tf32_abs_sum tc_step_terms=tc_norm s w x b oc j.
Proof.
  unfold tc_step_terms;rewrite mma_tf32_abs_sum_concat;unfold tc_norm.
  transitivity (zsum (tc_steps s) (fun st=>zsum 8 (fun c=>Z.abs (tc_pair_term (tc_step_channel s st c) (tc_step_tap s st))))).
  { apply zsum_ext;intros;rewrite mma_tf32_abs_sum_map;reflexivity. }
  rewrite (tc_steps_sum s (fun ic k=>Z.abs (tc_pair_term ic k)) ShapeValid).
  apply zsum_ext;intros t T;rewrite tc_term_identity by exact T;reflexivity.
Qed.
Lemma tc_norm_bound : tc_norm s w x b oc j<=tc_norm_limit.
Proof.
  unfold tc_norm;pose proof (tcs_terms _ Shape) as Terms;pose proof (tcs_kernel _ Shape).
  assert (Each:zsum (tc_terms s) (fun t=>Z.abs (tc_term_units s w x b oc j t))<=zsum (tc_terms s) (fun _=>2^410)).
  { apply zsum_le;intros t T;rewrite tc_term_identity by exact T.
    apply tc_pair_term_bound;[|apply Nat.mod_upper_bound;lia].
    apply Nat.Div0.div_lt_upper_bound;unfold tc_terms in T;lia. }
  assert (Const:forall n,zsum n (fun _=>2^410)=Z.of_nat n*2^410).
  { induction n;[reflexivity|rewrite zsum_succ,IHn;lia]. }
  rewrite Const in Each;unfold tc_norm_limit.
  assert (Z.of_nat (tc_terms s)*2^410<=4096*2^410) by (apply Z.mul_le_mono_nonneg_r;lia).
  change (2^423) with (8192*2^410);lia.
Qed.

(** Main per-output theorem. *)
Theorem tc_guarded_output_error_at : forall params,tc_profile_admissible params -> forall native value,
  mma_tf32_numerical_conformance params native ->
  tc_native_chain native s w x b n0 wp q row col (seq 0 (tc_steps s)) 0 value ->
  exists units,floating_finite_units Binary32 value=Some units /\
  Z.abs (mma_tf32_seed_scale*units-tc_ideal s w x b oc j)<=
    tc_budget params (tc_steps s*mma_tf32_rounding_allowances params) (tc_norm s w x b oc j).
Proof.
  intros params Admissible native value Conforming Chain.
  pose proof (tc_native_chain_pairs native s w x b n0 wp q row col _ 0 value Row tc_col_bound Chain) as Pairs.
  assert (Lengths:Forall (fun pair=>List.length (fst pair)=8%nat) (map (tc_pair s w x b n0 wp q row col) (seq 0 (tc_steps s)))).
  { apply Forall_forall;intros pair Member;apply in_map_iff in Member as [st [<- _]].
    cbn [fst tc_pair];unfold tc_left_words;rewrite length_map,length_seq;reflexivity. }
  pose proof (tc_chain_products_steps (tc_steps s) (le_n _)) as Products;fold tc_step_terms in Products.
  assert (Count:(List.length (map (tc_pair s w x b n0 wp q row col) (seq 0 (tc_steps s)))<=tc_chain_limit)%nat).
  { rewrite length_map,length_seq;unfold tc_chain_limit;pose proof (tc_steps_terms s Shape);pose proof (tcs_terms _ Shape);lia. }
  assert (Norm:mma_tf32_abs_sum tc_step_terms<=tc_norm_limit) by (rewrite tc_abs_identity;exact tc_norm_bound).
  destruct (native_pairs_chain_error_at params Admissible native _ value tc_step_terms Conforming Pairs Lengths Products Count Norm)
    as [units [Units Bound]].
  rewrite length_map,length_seq,tc_sum_identity,tc_abs_identity in Bound.
  exists units;split;[exact Units|exact Bound].
Qed.
Theorem tc_guarded_output_error : forall native value,
  a100_mma_tf32_numerical_conformance native ->
  tc_native_chain native s w x b n0 wp q row col (seq 0 (tc_steps s)) 0 value ->
  exists units,floating_finite_units Binary32 value=Some units /\
  Z.abs (mma_tf32_seed_scale*units-tc_ideal s w x b oc j)<=
    tc_a100_budget (tc_steps s*10) (tc_norm s w x b oc j).
Proof. exact (tc_guarded_output_error_at _ a100_tc_profile_admissible). Qed.
Lemma tc_pairs_native_chain : forall native steps seed final,
  native_pairs_chain native (map (tc_pair s w x b n0 wp q row col) steps) seed final ->
  tc_native_chain native s w x b n0 wp q row col steps seed final.
Proof.
  intros native steps;induction steps as [|st rest IH];intros seed final Chain;cbn in Chain;inversion Chain;subst.
  - constructor.
  - econstructor;[|apply IH;eassumption].
    rewrite (tc_step_input_exact s w x b n0 wp st q seed row col Row tc_col_bound);assumption.
Qed.
Theorem tc_guarded_output_exists_at : forall params,tc_profile_admissible params -> forall native,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  exists value,tc_native_chain native s w x b n0 wp q row col (seq 0 (tc_steps s)) 0 value.
Proof.
  intros params Admissible native Conforming Responds.
  assert (Lengths:Forall (fun pair=>List.length (fst pair)=8%nat) (map (tc_pair s w x b n0 wp q row col) (seq 0 (tc_steps s)))).
  { apply Forall_forall;intros pair Member;apply in_map_iff in Member as [st [<- _]].
    cbn [fst tc_pair];unfold tc_left_words;rewrite length_map,length_seq;reflexivity. }
  pose proof (tc_chain_products_steps (tc_steps s) (le_n _)) as Products;fold tc_step_terms in Products.
  assert (Count:(List.length (map (tc_pair s w x b n0 wp q row col) (seq 0 (tc_steps s)))<=tc_chain_limit)%nat).
  { rewrite length_map,length_seq;unfold tc_chain_limit;pose proof (tc_steps_terms s Shape);pose proof (tcs_terms _ Shape);lia. }
  assert (Norm:mma_tf32_abs_sum tc_step_terms<=tc_norm_limit) by (rewrite tc_abs_identity;exact tc_norm_bound).
  destruct (native_pairs_chain_exists_at params Admissible native _ tc_step_terms Conforming Responds Lengths Products Count Norm) as [value Chain].
  exists value;apply tc_pairs_native_chain;exact Chain.
Qed.
Theorem tc_guarded_output_exists : forall native,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  exists value,tc_native_chain native s w x b n0 wp q row col (seq 0 (tc_steps s)) 0 value.
Proof. exact (tc_guarded_output_exists_at _ a100_tc_profile_admissible). Qed.
End Output.

(** One guarded output of the TF32 phase machine (#442). The PTX fragment layout delivers to every
    scalar output the eight weights of its own channel and the eight input words of its own slot for
    the instruction step of its phase class; under the device premise the chained instructions
    return a finite word within [10*steps] allowances of the exact sum of the declared source terms.
    Indices past the phase's terms are zero on both operands, absent (border) terms have a zero
    input operand, and every present term of the output is a term of its phase: the products of
    the chain sum to the exact ideal of all present terms. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaTerms Tf32MmaChain Tf32MmaOperands Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvOutput.
From Kcert.Analyses.numerics Require Import Tf32SourceChain Tf32ConvNumerics.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseShape.
Import ListNotations.
Open Scope Z_scope.

Lemma tq_prefix_zsum : forall f n,tf32_prefix_sum f n=zsum n f.
Proof. intros f n;induction n as [|n IH];[reflexivity|cbn [tf32_prefix_sum];rewrite IH,zsum_succ;reflexivity]. Qed.

(** ** Fragment layout *)
Definition tq_left_words s gm (w:nat->Z) tile n0 oc st :=
  map (fun c=>tq_a_word s w (tq_slot_phase s gm tile n0) oc (8*st+c)) (seq 0 8).
Definition tq_right_words s gm (x:nat->Z) tile n st :=
  map (fun k=>if tq_slot_activeb s gm tile n then
    tq_b_word s x (tq_slot_phase s gm tile n) (tq_tile_batch s gm tile) (tq_slot_position s gm tile n) (8*st+k) else 0) (seq 0 8).
Theorem tq_step_input_exact : forall s gm w x tile m0 n0 st seed row col,(row<16)%nat -> (col<8)%nat ->
  tq_step_input s gm w x tile m0 n0 st seed row col=
  {|mma_tf32_left:=tq_left_words s gm w tile n0 (m0+row) st;mma_tf32_right:=tq_right_words s gm x tile (n0+col) st;
    mma_tf32_accumulator:=seed|}.
Proof.
  intros s gm w x tile m0 n0 st seed row col Row Col;unfold tq_step_input,ptx_mma_input;f_equal.
  - unfold tq_left_words;apply map_ext_in;intros c Hc;apply in_seq in Hc.
    unfold tq_a_register,ptx_a_lane,ptx_a_register.
    pose proof (Nat.div_mod row 8 ltac:(lia)) as Dr;pose proof (Nat.mod_upper_bound row 8 ltac:(lia)).
    pose proof (Nat.div_mod c 4 ltac:(lia)) as Dc;pose proof (Nat.mod_upper_bound c 4 ltac:(lia)).
    assert (Hr:(row/8<2)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
    assert (Hc4:(c/4<2)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
    rewrite (tc_div_eq ((row mod 8)*4+c mod 4) 4 (row mod 8) (c mod 4)) by lia.
    rewrite (tc_mod_eq ((row mod 8)*4+c mod 4) 4 (row mod 8) (c mod 4)) by lia.
    rewrite (tc_mod_eq (row/8+2*(c/4)) 2 (c/4) (row/8)) by lia.
    rewrite (tc_div_eq (row/8+2*(c/4)) 2 (c/4) (row/8)) by lia.
    f_equal;lia.
  - unfold tq_right_words;apply map_ext_in;intros k Hk;apply in_seq in Hk.
    unfold tq_b_register,ptx_b_lane,ptx_b_register.
    pose proof (Nat.div_mod k 4 ltac:(lia));pose proof (Nat.mod_upper_bound k 4 ltac:(lia)).
    rewrite (tc_div_eq (col*4+k mod 4) 4 col (k mod 4)) by lia.
    rewrite (tc_mod_eq (col*4+k mod 4) 4 col (k mod 4)) by lia.
    replace (8*st+k mod 4+4*(k/4))%nat with (8*st+k)%nat by lia;reflexivity.
Qed.

(** ** The declared terms of one output: present terms only *)
Definition tq_weight_word s (w:nat->Z) oc k := tf32_rna_word (w (tq_weight_index s oc k)).
Definition tq_input_word s (x:nat->Z) b p k := tf32_rna_word (x (tq_input_index s b p k)).
Definition tq_term_units s w x b oc p k :=
  if tq_insideb s p k then tc_units (tq_weight_word s w oc k)*tc_units (tq_input_word s x b p k) else 0.
Definition tq_ideal s w x b oc p := zsum (tq_terms s) (tq_term_units s w x b oc p).
Definition tq_norm s w x b oc p := zsum (tq_terms s) (fun k=>Z.abs (tq_term_units s w x b oc p k)).

Lemma tq_steps_bound : forall s ph,tq_shape_facts s -> (tq_phase_count s ph<=8*tq_phase_steps s ph)%nat /\ (tq_phase_steps s ph<=512)%nat.
Proof.
  intros s ph Shape;pose proof (tqs_terms _ Shape);pose proof (tq_phase_count_le s ph);unfold tq_phase_steps.
  pose proof (Nat.div_mod (tq_phase_count s ph+7) 8 ltac:(lia));pose proof (Nat.mod_upper_bound (tq_phase_count s ph+7) 8 ltac:(lia)).
  split;[lia|];assert ((tq_phase_count s ph+7)/8<513)%nat by (apply Nat.Div0.div_lt_upper_bound;lia);lia.
Qed.

(** ** The coordinates and phase class of an active slot *)
Open Scope nat_scope.
Lemma tq_slot_phase_tile : forall s g t n,tq_geometry_validb s g=true -> tq_slot_phase s g t (8*(n/8))=tq_slot_phase s g t n.
Proof.
  intros s g t n Valid;unfold tq_geometry_validb in Valid;repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[[[[[_ _] _] _] _] Slots] _];apply Nat.eqb_eq in Slots.
  unfold tq_slot_phase,tq_slot_rw,tq_sub;f_equal.
  destruct (Nat.eq_dec (tq_step_w s) 0) as [Z|NZ];[rewrite Z;reflexivity|].
  apply Nat.Div0.mod_divides in Slots as [c Slots].
  replace (tg_slots g/tq_step_w s) with (8*c)
    by (rewrite Slots;replace (8*tq_step_w s*c) with ((8*c)*tq_step_w s) by nia;rewrite Nat.div_mul by lia;reflexivity).
  rewrite <-!Nat.Div0.div_div,(Nat.mul_comm 8 (n/8)),Nat.div_mul by lia;reflexivity.
Qed.
Lemma tq_active_slot_coordinates : forall s g t n,tq_shape_facts s -> tq_slot_activeb s g t n=true ->
  let p:=tq_slot_position s g t n in
  tq_pos_d s p=tq_slot_od s g t /\ tq_pos_h s p=tq_slot_oh s g t n /\ tq_pos_w s p=tq_slot_ow s g t n /\
  tq_slot_rw s g n<tq_step_w s /\ tq_slot_local s g n/tg_cols g<tg_trows g /\
  tq_slot_od s g t<tq_out_d s /\ tq_slot_oh s g t n<tq_out_h s /\ tq_slot_ow s g t n<tq_out_w s.
Proof.
  intros s g t n Shape Active p;unfold tq_slot_activeb in Active;repeat rewrite Bool.andb_true_iff in Active.
  destruct Active as [[[[Rw R] D] H] W];apply Nat.ltb_lt in Rw,R,D,H,W.
  unfold p,tq_slot_position,tq_pos_d,tq_pos_h,tq_pos_w.
  set (pd:=tq_slot_od s g t) in *;set (ph:=tq_slot_oh s g t n) in *;set (pw:=tq_slot_ow s g t n) in *.
  rewrite (tc_div_eq ((pd*tq_out_h s+ph)*tq_out_w s+pw) (tq_out_w s) (pd*tq_out_h s+ph) pw) by lia.
  rewrite (tc_mod_eq ((pd*tq_out_h s+ph)*tq_out_w s+pw) (tq_out_w s) (pd*tq_out_h s+ph) pw) by lia.
  rewrite (tc_div_eq (pd*tq_out_h s+ph) (tq_out_h s) pd ph) by lia.
  rewrite (tc_mod_eq (pd*tq_out_h s+ph) (tq_out_h s) pd ph) by lia.
  repeat split;lia.
Qed.
(** The phase class of an active slot is that of its output position. *)
Lemma tq_active_slot_phase : forall s g t n,tq_shape_facts s -> tq_slot_activeb s g t n=true ->
  tq_pos_phase s (tq_slot_position s g t n)=tq_slot_phase s g t n.
Proof.
  intros s g t n Shape Active.
  destruct (tq_active_slot_coordinates s g t n Shape Active) as [Pd [Ph [Pw [Rw _]]]].
  destruct (tqs_d _ Shape) as [_ _ Sd _ _];destruct (tqs_h _ Shape) as [_ _ Sh _ _];destruct (tqs_w _ Shape) as [_ _ Sw _ _].
  unfold tq_pos_phase;rewrite Pd,Ph,Pw.
  unfold tq_slot_od,tq_slot_oh,tq_slot_ow,tq_slot_phase.
  set (dh:=tq_tile_dh s g t).
  assert (Dh:dh<tq_step_d s*tq_step_h s) by (unfold dh,tq_tile_dh,tq_dh_phases;apply Nat.mod_upper_bound;nia).
  assert (Q:dh/tq_step_h s<tq_step_d s) by (apply Nat.Div0.div_lt_upper_bound;lia).
  set (X:=tq_tile_rgroup s g t*tg_trows g+tq_slot_local s g n/tg_cols g).
  set (Y:=tq_tile_cseg s g t*tg_cols g+tq_slot_local s g n mod tg_cols g).
  assert (Ed:(tq_step_d s*tq_tile_plane s g t+dh/tq_step_h s) mod tq_step_d s=dh/tq_step_h s)
    by (apply (tc_mod_eq _ _ (tq_tile_plane s g t));lia).
  assert (Eh:(tq_step_h s*X+dh mod tq_step_h s) mod tq_step_h s=dh mod tq_step_h s)
    by (apply (tc_mod_eq _ _ X);[apply Nat.mod_upper_bound;lia|lia]).
  assert (Ew:(tq_step_w s*Y+tq_slot_rw s g n) mod tq_step_w s=tq_slot_rw s g n) by (apply (tc_mod_eq _ _ Y);lia).
  rewrite Ed,Eh,Ew.
  pose proof (Nat.div_mod dh (tq_step_h s) ltac:(lia));nia.
Qed.
Open Scope Z_scope.

(** The A100 instances below are checked by conversion against the profile theorems; the
    budget recursion is compared by its arguments, never unfolded (#561). *)
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].
Section Output.
Variable s:tq_shape.
Variable gm:tg_geometry.
Variables w x:nat->Z.
Variables tile m0 n0 row col:nat.
Hypothesis ShapeValid:tq_shape_validb s=true.
Let Shape:=tq_shape_validb_facts s ShapeValid.
Hypothesis GeometryValid:tq_geometry_validb s gm=true.
Hypothesis WeightsValid:tc_words_valid w.
Hypothesis InputsValid:tc_words_valid x.
Hypothesis Guard:tq_guardb s gm w x tile=true.
Hypothesis Row:(row<16)%nat.
Hypothesis Col:(col<8)%nat.
Let oc:=(m0+row)%nat.
Let n:=(n0+col)%nat.
Hypothesis Channel:(oc<tq_out_channels s)%nat.
Hypothesis Slot:(n<tg_slots gm)%nat.
Hypothesis Active:tq_slot_activeb s gm tile n=true.
Hypothesis Tile0:n0=(8*(n/8))%nat.
Let b:=tq_tile_batch s gm tile.
Let p:=tq_slot_position s gm tile n.
Let ph:=tq_slot_phase s gm tile n.

Lemma tq_left_phase : tq_slot_phase s gm tile n0=ph.
Proof. rewrite Tile0;apply tq_slot_phase_tile,GeometryValid. Qed.

Lemma tq_guard_weights_ok : forall index,(index<tq_out_channels s*tq_terms s)%nat -> tc_okb (w index)=true.
Proof.
  intros index Bound;unfold tq_guardb in Guard;apply Bool.andb_true_iff in Guard as [Weights _].
  rewrite forallb_forall in Weights;apply Weights,in_seq;lia.
Qed.
(** Every present input word of an active output is guarded. *)
Open Scope nat_scope.
Lemma tq_guard_inputs_ok : forall k,k<tq_terms s -> tq_insideb s p k=true -> tc_okb (x (tq_input_index s b p k))=true.
Proof.
  intros k K Inside;unfold tq_guardb in Guard;apply Bool.andb_true_iff in Guard as [_ Staged].
  unfold tq_staged_smallb in Staged;rewrite forallb_forall in Staged.
  specialize (Staged n ltac:(apply in_seq;lia));rewrite Active,forallb_forall in Staged.
  pose proof (tq_inside_phase_term s Shape p k Inside) as Phase.
  pose proof (tq_active_slot_phase s gm tile n Shape Active) as PP;fold p ph in PP;rewrite PP in Phase.
  assert (Member:In k (tq_phase_terms s ph)) by (unfold tq_phase_terms;apply filter_In;split;[apply in_seq;lia|exact Phase]).
  destruct (In_nth _ _ 0 Member) as [j [J Nth]].
  specialize (Staged j ltac:(apply in_seq;unfold tq_phase_count;fold ph;lia));cbv zeta in Staged.
  fold b p ph in Staged;unfold tq_phase_term in Staged;rewrite Nth,Inside in Staged;exact Staged.
Qed.
Lemma tq_guard_inputs : forall k,k<tq_terms s -> tq_insideb s p k=true -> tc_smallb (x (tq_input_index s b p k))=true.
Proof. intros k K Inside;pose proof (tq_guard_inputs_ok k K Inside) as Ok;apply Bool.andb_true_iff in Ok;tauto. Qed.
Lemma tq_guard_weights : forall index,(index<tq_out_channels s*tq_terms s)%nat -> tc_smallb (w index)=true.
Proof. intros index Bound;pose proof (tq_guard_weights_ok index Bound) as Ok;apply Bool.andb_true_iff in Ok;tauto. Qed.
Open Scope Z_scope.

Definition tq_pair_term j :=
  if Nat.ltb j (tq_phase_count s ph) then tq_term_units s w x b oc p (tq_phase_term s ph j) else 0.
Lemma tq_pair_operands : forall j,
  mma_tf32_operandb (tq_a_word s w ph oc j)=true /\ mma_tf32_operandb (tq_b_word s x ph b p j)=true /\
  tc_units (tq_a_word s w ph oc j)*tc_units (tq_b_word s x ph b p j)=tq_pair_term j.
Proof.
  intros j;unfold tq_a_word,tq_b_word,tq_pair_term,tq_term_units,tq_weight_word,tq_input_word.
  destruct tc_zero_operand as [Zo Zu].
  destruct (Nat.ltb_spec j (tq_phase_count s ph)) as [J|J];cbn [andb].
  - destruct (tq_phase_term_member s ph j J) as [K _].
    pose proof (tq_guard_weights_ok (tq_weight_index s oc (tq_phase_term s ph j))
      (tq_weight_index_bound s Shape oc _ Channel K)) as WOk;apply Bool.andb_true_iff in WOk as [WS WN].
    destruct (tc_small_operand_raw _ (WeightsValid _) WS WN) as [Wo _].
    destruct (tq_insideb s p (tq_phase_term s ph j)) eqn:Inside.
    + pose proof (tq_guard_inputs_ok _ K Inside) as XOk;apply Bool.andb_true_iff in XOk as [XS XN].
      destruct (tc_small_operand_raw _ (InputsValid _) XS XN) as [Xo _].
      split;[exact Wo|split;[exact Xo|reflexivity]].
    + split;[exact Wo|split;[exact Zo|unfold tc_units at 2;rewrite Zu;lia]].
  - split;[exact Zo|split;[exact Zo|unfold tc_units;rewrite Zu;reflexivity]].
Qed.

Lemma tq_pair_products : forall st,
  mma_tf32_products (tq_left_words s gm w tile n0 oc st) (tq_right_words s gm x tile n st)=
  Some (map (fun c=>tq_pair_term (8*st+c)) (seq 0 8)).
Proof.
  intros st;unfold tq_left_words,tq_right_words;rewrite tq_left_phase;fold b p ph;rewrite Active.
  rewrite (tc_products_map (fun c=>tq_a_word s w ph oc (8*st+c)) (fun c=>tq_b_word s x ph b p (8*st+c))).
  - f_equal;apply map_ext;intros c;destruct (tq_pair_operands (8*st+c)) as [_ [_ E]];exact E.
  - intros c _;destruct (tq_pair_operands (8*st+c)) as [A [B _]];split;assumption.
Qed.

Definition tq_pair st := (tq_left_words s gm w tile n0 oc st,tq_right_words s gm x tile n st).
Lemma tq_chain_products_steps : forall count,
  mma_tf32_chain_products (map tq_pair (seq 0 count))=
  Some (concat (map (fun st=>map (fun c=>tq_pair_term (8*st+c)) (seq 0 8)) (seq 0 count))).
Proof.
  intros count;induction count;[reflexivity|].
  rewrite seq_S,!map_app,concat_app.
  apply mma_tf32_chain_products_app;[exact IHcount|].
  cbn [map];unfold tq_pair;rewrite mma_tf32_chain_products_cons;rewrite tq_pair_products;cbn [mma_tf32_chain_products concat];rewrite ?app_nil_r;reflexivity.
Qed.

Definition tq_step_terms :=
  concat (map (fun st=>map (fun c=>tq_pair_term (8*st+c)) (seq 0 8)) (seq 0 (tq_phase_steps s ph))).
(** The chain's products sum over the phase's terms: the present terms of the output. *)
Lemma tq_phase_sum : forall f:nat->Z,
  zsum (tq_phase_steps s ph) (fun st=>zsum 8 (fun c=>if Nat.ltb (8*st+c) (tq_phase_count s ph)
    then f (tq_phase_term s ph (8*st+c)) else 0))=
  zsum (tq_terms s) (fun k=>if tq_phase_termb s ph k then f k else 0).
Proof.
  intros f;destruct (tq_steps_bound s ph Shape) as [Pad _].
  transitivity (zsum (tq_phase_steps s ph*8) (fun j=>if Nat.ltb j (tq_phase_count s ph) then f (tq_phase_term s ph j) else 0)).
  { rewrite zsum_mul;apply zsum_ext;intros i _;apply zsum_ext;intros j _;cbn beta;
      replace (8*i+j)%nat with (i*8+j)%nat by lia;reflexivity. }
  replace (tq_phase_steps s ph*8)%nat with (tq_phase_count s ph+(tq_phase_steps s ph*8-tq_phase_count s ph))%nat by lia.
  rewrite zsum_add.
  rewrite (zsum_ext (tq_phase_steps s ph*8-tq_phase_count s ph) _ (fun _=>0)).
  2:{ intros i _;destruct (Nat.ltb_spec (tq_phase_count s ph+i) (tq_phase_count s ph));[lia|reflexivity]. }
  rewrite zsum_zero,Z.add_0_r.
  rewrite <-(tg_prefix_filter (tq_phase_termb s ph) f (tq_terms s)).
  unfold tq_phase_count,tq_phase_term,tq_phase_terms.
  rewrite tq_prefix_zsum;apply zsum_ext;intros i I;apply Nat.ltb_lt in I;rewrite I;reflexivity.
Qed.
Lemma tq_units_phase : forall k,(k<tq_terms s)%nat ->
  (if tq_phase_termb s ph k then tq_term_units s w x b oc p k else 0)=tq_term_units s w x b oc p k.
Proof.
  intros k K;destruct (tq_phase_termb s ph k) eqn:Phase;[reflexivity|].
  unfold tq_term_units;destruct (tq_insideb s p k) eqn:Inside;[|reflexivity].
  pose proof (tq_inside_phase_term s Shape p k Inside) as P.
  pose proof (tq_active_slot_phase s gm tile n Shape Active) as PP;fold p ph in PP;rewrite PP in P;congruence.
Qed.
Lemma tq_sum_identity : mma_tf32_sum tq_step_terms=tq_ideal s w x b oc p.
Proof.
  unfold tq_step_terms;rewrite mma_tf32_sum_concat;unfold tq_ideal.
  transitivity (zsum (tq_phase_steps s ph) (fun st=>zsum 8 (fun c=>if Nat.ltb (8*st+c) (tq_phase_count s ph)
    then tq_term_units s w x b oc p (tq_phase_term s ph (8*st+c)) else 0))).
  { apply zsum_ext;intros st _;rewrite mma_tf32_sum_map;apply zsum_ext;intros c _;reflexivity. }
  rewrite tq_phase_sum;apply zsum_ext;intros k K;apply tq_units_phase,K.
Qed.
Lemma tq_abs_identity : mma_tf32_abs_sum tq_step_terms=tq_norm s w x b oc p.
Proof.
  unfold tq_step_terms;rewrite mma_tf32_abs_sum_concat;unfold tq_norm.
  transitivity (zsum (tq_phase_steps s ph) (fun st=>zsum 8 (fun c=>if Nat.ltb (8*st+c) (tq_phase_count s ph)
    then Z.abs (tq_term_units s w x b oc p (tq_phase_term s ph (8*st+c))) else 0))).
  { apply zsum_ext;intros st _;rewrite mma_tf32_abs_sum_map;apply zsum_ext;intros c _;unfold tq_pair_term;
      destruct (Nat.ltb _ _);reflexivity. }
  rewrite (tq_phase_sum (fun k=>Z.abs (tq_term_units s w x b oc p k)));apply zsum_ext;intros k K.
  rewrite <-(tq_units_phase k K) at 2;destruct (tq_phase_termb s ph k);reflexivity.
Qed.

Lemma tq_term_bound : forall k,(k<tq_terms s)%nat -> Z.abs (tq_term_units s w x b oc p k)<=2^410.
Proof.
  intros k K;unfold tq_term_units,tq_weight_word,tq_input_word.
  destruct (tq_insideb s p k) eqn:Inside;[|cbn;lia].
  destruct (tc_small_units _ (WeightsValid _) (tq_guard_weights (tq_weight_index s oc k)
    (tq_weight_index_bound s Shape oc k Channel K))) as [uw [Uw Bw]].
  destruct (tc_small_units _ (InputsValid _) (tq_guard_inputs k K Inside)) as [ux [Ux Bx]].
  unfold tc_units;rewrite Uw,Ux;rewrite Z.abs_mul.
  change (2^410) with (2^205*2^205);apply Z.mul_le_mono_nonneg;lia.
Qed.
Lemma tq_norm_bound : tq_norm s w x b oc p<=tc_norm_limit.
Proof.
  unfold tq_norm;pose proof (tqs_terms _ Shape) as Terms.
  assert (Each:zsum (tq_terms s) (fun k=>Z.abs (tq_term_units s w x b oc p k))<=zsum (tq_terms s) (fun _=>2^410))
    by (apply zsum_le;intros k K;apply tq_term_bound,K).
  assert (Const:forall m,zsum m (fun _=>2^410)=Z.of_nat m*2^410) by (induction m;[reflexivity|rewrite zsum_succ,IHm;lia]).
  rewrite Const in Each;unfold tc_norm_limit.
  assert (Z.of_nat (tq_terms s)*2^410<=4096*2^410) by (apply Z.mul_le_mono_nonneg_r;lia).
  change (2^423) with (8192*2^410);lia.
Qed.

Lemma tq_native_chain_pairs : forall native steps seed final,
  tq_native_chain native s gm w x tile m0 n0 row col steps seed final ->
  native_pairs_chain native (map tq_pair steps) seed final.
Proof.
  intros native steps seed final Chain;induction Chain;cbn;[constructor|].
  econstructor;[|exact IHChain].
  rewrite (tq_step_input_exact s gm w x tile m0 n0 st seed row col Row Col) in H;exact H.
Qed.
Lemma tq_pairs_native_chain : forall native steps seed final,
  native_pairs_chain native (map tq_pair steps) seed final ->
  tq_native_chain native s gm w x tile m0 n0 row col steps seed final.
Proof.
  intros native steps;induction steps as [|st rest IH];intros seed final Chain;cbn in Chain.
  - inversion Chain as [seed0 E0 E1|];subst final;constructor.
  - inversion Chain as [|lhs rhs rest0 seed0 middle final0 Here Later E0 E1 E2];subst.
    econstructor;[|apply IH;exact Later].
    rewrite (tq_step_input_exact s gm w x tile m0 n0 st seed row col Row Col);exact Here.
Qed.
Lemma tq_pair_lengths : forall steps,Forall (fun pair=>List.length (fst pair)=8%nat) (map tq_pair steps).
Proof.
  intros steps;apply Forall_forall;intros pair Member;apply in_map_iff in Member as [st [<- _]].
  cbn [fst tq_pair];unfold tq_left_words;rewrite length_map,length_seq;reflexivity.
Qed.

(** Main per-output theorem: the chain of the output's phase steps. *)
Theorem tq_guarded_output_error_at : forall params,tc_profile_admissible params -> forall native value,
  mma_tf32_numerical_conformance params native ->
  tq_native_chain native s gm w x tile m0 n0 row col (seq 0 (tq_phase_steps s ph)) 0 value ->
  exists units,floating_finite_units Binary32 value=Some units /\
  Z.abs (mma_tf32_seed_scale*units-tq_ideal s w x b oc p)<=tc_budget params (tq_phase_steps s ph*mma_tf32_rounding_allowances params) (tq_norm s w x b oc p).
Proof.
  intros params Admissible native value Conforming Chain.
  pose proof (tq_native_chain_pairs native _ 0 value Chain) as Pairs.
  pose proof (tq_chain_products_steps (tq_phase_steps s ph)) as Products;fold tq_step_terms in Products.
  assert (Count:(List.length (map tq_pair (seq 0 (tq_phase_steps s ph)))<=tc_chain_limit)%nat).
  { rewrite length_map,length_seq;unfold tc_chain_limit;destruct (tq_steps_bound s ph Shape);lia. }
  assert (Norm:mma_tf32_abs_sum tq_step_terms<=tc_norm_limit) by (rewrite tq_abs_identity;exact tq_norm_bound).
  destruct (native_pairs_chain_error_at params Admissible native _ value tq_step_terms Conforming Pairs (tq_pair_lengths _) Products Count Norm)
    as [units [Units Bound]].
  rewrite length_map,length_seq,tq_sum_identity,tq_abs_identity in Bound.
  exists units;split;[exact Units|exact Bound].
Qed.
Theorem tq_guarded_output_error : forall native value,
  a100_mma_tf32_numerical_conformance native ->
  tq_native_chain native s gm w x tile m0 n0 row col (seq 0 (tq_phase_steps s ph)) 0 value ->
  exists units,floating_finite_units Binary32 value=Some units /\
  Z.abs (mma_tf32_seed_scale*units-tq_ideal s w x b oc p)<=tc_a100_budget (tq_phase_steps s ph*10) (tq_norm s w x b oc p).
Proof. exact (tq_guarded_output_error_at _ a100_tc_profile_admissible). Qed.
Theorem tq_guarded_output_exists_at : forall params,tc_profile_admissible params -> forall native,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  exists value,tq_native_chain native s gm w x tile m0 n0 row col (seq 0 (tq_phase_steps s ph)) 0 value.
Proof.
  intros params Admissible native Conforming Responds.
  pose proof (tq_chain_products_steps (tq_phase_steps s ph)) as Products;fold tq_step_terms in Products.
  assert (Count:(List.length (map tq_pair (seq 0 (tq_phase_steps s ph)))<=tc_chain_limit)%nat).
  { rewrite length_map,length_seq;unfold tc_chain_limit;destruct (tq_steps_bound s ph Shape);lia. }
  assert (Norm:mma_tf32_abs_sum tq_step_terms<=tc_norm_limit) by (rewrite tq_abs_identity;exact tq_norm_bound).
  destruct (native_pairs_chain_exists_at params Admissible native _ tq_step_terms Conforming Responds (tq_pair_lengths _) Products Count Norm)
    as [value Chain].
  exists value;apply tq_pairs_native_chain;exact Chain.
Qed.
Theorem tq_guarded_output_exists : forall native,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  exists value,tq_native_chain native s gm w x tile m0 n0 row col (seq 0 (tq_phase_steps s ph)) 0 value.
Proof. exact (tq_guarded_output_exists_at _ a100_tc_profile_admissible). Qed.
End Output.

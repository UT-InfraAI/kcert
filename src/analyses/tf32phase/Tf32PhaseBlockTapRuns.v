(** * Outputs and runs of the block-tap TF32 phase machine (spec/machine/Tf32PhaseBlockTapContraction.v).
    One output: the PTX fragment layout delivers to output slot [n] and channel [m] of a tile, at
    instruction step [st], the eight input words of its slot (A) and the eight weight words of its
    channel (B) at indices [8*st .. 8*st+7]. Under the device premise and the caller's value premises
    on the packed weights [w] and the input [x] (every word valid, below [tc_limit], and zero or normal),
    the chained instructions return a finite word within [10*steps] allowances of the exact sum of the
    declared source terms [tq_ideal s (tb_weight_view s w) x b oc p]: the block-tap indices are a
    permutation of the phase's terms (Tf32PhaseBlockTapTerms), an absent term is a zero input operand,
    and every present term of the output is a term of its phase.

    Runs (as analyses/tf32phase/Tf32PhaseRuns.v): every reachable state publishes each output at most
    once, with a value its block may publish; a finished state publishes every output exactly once;
    under the device premises and the value premises every maximal run is finished and a finished run
    exists. The tiles partition the outputs: an output's tile is its batch, channel block, phase-domain
    plane and band, and within the tile it is phase [ph], slot [n] and tile channel [m].

    Final theorems (all hypotheses explicit; [w] is the packed weight buffer):
    - [tb_finished_run_exists_initial : forall native s g rows grid w x,
         tb_shape_validb s=true -> tb_geometry_validb s g=true -> 0<grid ->
         forall params, tc_profile_admissible params -> mma_tf32_numerical_conformance params native ->
         mma_tf32_native_responds_at params native ->
         tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
         tc_words_normal w -> tc_words_normal x ->
         exists actions final, tb_run native s g rows grid w x actions tg_initial final /\
           tb_finished s g rows grid final]
    - [tb_maximal_finished_initial : (same hypotheses) -> forall actions state,
         tb_run native s g rows grid w x actions tg_initial state ->
         (forall action next, ~tb_step native s g rows grid w x action state next) ->
         tb_finished s g rows grid state]
    - [tb_finished_publication : forall native s g rows grid w x,
         tb_shape_validb s=true -> tb_geometry_validb s g=true -> 0<grid ->
         forall actions state, tb_run native s g rows grid w x actions tg_initial state ->
         tb_finished s g rows grid state ->
         NoDup (map fst (tg_log state)) /\
         (forall r p, r<rows -> p<tq_out_plane s -> exists v, In (tq_output_index s r p,v) (tg_log state)) /\
         (forall idx v, In (idx,v) (tg_log state) ->
            exists r p, r<rows /\ p<tq_out_plane s /\ idx=tq_output_index s r p)]
    - per output, [tb_output_error_at] / [tb_output_exists_at] (Section [Output]). *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction
  Tf32PhaseBlockTapContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaTerms Tf32MmaChain Tf32MmaOperands Tf32MmaOutput
  Tf32MmaRuns.
From Kcert.Analyses.tf32conv Require Import Tf32ConvRuns Tf32ConvDischarge.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseShape Tf32PhaseOutput Tf32PhaseBlockTapTerms.
Import ListNotations.
Open Scope nat_scope.

(** ** Geometry *)
Record tb_geometry_facts s g : Prop := {
  tbg_band:0<tb_band g;
  tbg_height:tq_height s=tb_band g*tb_bands s g}.
Lemma tb_geometry_validb_facts : forall s g,tb_geometry_validb s g=true -> tb_geometry_facts s g.
Proof.
  intros s g Valid;unfold tb_geometry_validb in Valid;apply Bool.andb_true_iff in Valid as [B H].
  apply Nat.ltb_lt in B;apply Nat.eqb_eq in H.
  constructor;[exact B|unfold tb_bands;pose proof (Nat.div_mod (tq_height s) (tb_band g) ltac:(lia));lia].
Qed.

(** The residues of a phase index below 8. *)
Lemma tb_phase_residues : forall s ph,tb_shape_facts s -> ph<8 ->
  tq_phase_rd s ph<2 /\ tq_phase_rh s ph<2 /\ tq_phase_rw s ph<2 /\
  ph=(tq_phase_rd s ph*2+tq_phase_rh s ph)*2+tq_phase_rw s ph.
Proof.
  intros s ph F Ph;unfold tq_phase_rd,tq_phase_rh,tq_phase_rw;rewrite (tbs_step_w s F),(tbs_step_h s F).
  pose proof (Nat.div_mod ph 2 ltac:(lia));pose proof (Nat.div_mod (ph/2) 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound ph 2 ltac:(lia));pose proof (Nat.mod_upper_bound (ph/2) 2 ltac:(lia)).
  assert (ph/2<4) by (apply Nat.Div0.div_lt_upper_bound;lia).
  assert (ph/2/2<2) by (apply Nat.Div0.div_lt_upper_bound;lia).
  repeat split;lia.
Qed.

Section Position.
Variable s:tq_shape.
Variable g:tb_geometry.
Hypothesis ShapeValid:tb_shape_validb s=true.
Hypothesis GeometryValid:tb_geometry_validb s g=true.
Let F:=tb_shape_validb_facts s ShapeValid.
Let Shape:=tq_shape_validb_facts s (tbs_valid s F).
Let Geo:=tb_geometry_validb_facts s g GeometryValid.

Lemma tb_extents_positive : 0<tq_depth s /\ 0<tq_height s /\ 0<tq_width s /\ 0<tb_bands s g /\ 0<tb_ocb s.
Proof.
  pose proof (tqx_extent _ _ _ _ _ (tqs_d _ Shape));pose proof (tqx_extent _ _ _ _ _ (tqs_h _ Shape)).
  pose proof (tqx_extent _ _ _ _ _ (tqs_w _ Shape));pose proof (tbg_height s g Geo);pose proof (tbs_oc64 s F).
  pose proof (tqs_oc _ Shape).
  split;[lia|split;[lia|split;[lia|split;[destruct (tb_bands s g);lia|destruct (tb_ocb s);lia]]]].
Qed.

(** The coordinates of the output of phase [ph] at slot [n] of a tile. *)
Lemma tb_position_coordinates : forall t ph n,ph<8 -> n<tb_slots s g ->
  let p:=tb_position s g t ph n in
  p<tq_out_plane s /\
  tq_pos_d s p=2*tb_tile_plane s g t+tq_phase_rd s ph /\
  tq_pos_h s p=2*tb_slot_qh s g t n+tq_phase_rh s ph /\
  tq_pos_w s p=2*tb_slot_qw s n+tq_phase_rw s ph /\
  tb_tile_plane s g t<tq_depth s /\ tb_slot_qh s g t n<tq_height s /\ tb_slot_qw s n<tq_width s.
Proof.
  intros t ph n Ph N p.
  destruct tb_extents_positive as [D0 [H0 [W0 [NB0 _]]]].
  destruct (tb_phase_residues s ph F Ph) as [Rd [Rh [Rw _]]].
  pose proof (tbg_band s g Geo) as B0;pose proof (tbg_height s g Geo) as HE.
  assert (Pl:tb_tile_plane s g t<tq_depth s) by (apply Nat.mod_upper_bound;lia).
  assert (Bd:tb_tile_band s g t<tb_bands s g) by (apply Nat.mod_upper_bound;lia).
  assert (Nq:n/tq_width s<tb_band g) by (apply Nat.Div0.div_lt_upper_bound;unfold tb_slots in N;lia).
  assert (Qh:tb_slot_qh s g t n<tq_height s).
  { unfold tb_slot_qh;rewrite HE.
    assert (tb_band g*tb_tile_band s g t+tb_band g<=tb_band g*tb_bands s g) by nia;lia. }
  assert (Qw:tb_slot_qw s n<tq_width s) by (apply Nat.mod_upper_bound;lia).
  set (od:=2*tb_tile_plane s g t+tq_phase_rd s ph) in *;set (oh:=2*tb_slot_qh s g t n+tq_phase_rh s ph) in *;
    set (ow:=2*tb_slot_qw s n+tq_phase_rw s ph) in *.
  assert (Od:od<tq_out_d s) by (rewrite (tbs_out_d s F);unfold od;lia).
  assert (Oh:oh<tq_out_h s) by (rewrite (tbs_out_h s F);unfold oh;lia).
  assert (Ow:ow<tq_out_w s) by (rewrite (tbs_out_w s F);unfold ow;lia).
  assert (Pe:p=(od*tq_out_h s+oh)*tq_out_w s+ow) by reflexivity.
  unfold tq_pos_d,tq_pos_h,tq_pos_w;rewrite Pe.
  rewrite (tc_div_eq ((od*tq_out_h s+oh)*tq_out_w s+ow) (tq_out_w s) (od*tq_out_h s+oh) ow) by lia.
  rewrite (tc_mod_eq ((od*tq_out_h s+oh)*tq_out_w s+ow) (tq_out_w s) (od*tq_out_h s+oh) ow) by lia.
  rewrite (tc_div_eq (od*tq_out_h s+oh) (tq_out_h s) od oh) by lia.
  rewrite (tc_mod_eq (od*tq_out_h s+oh) (tq_out_h s) od oh) by lia.
  split;[|repeat split;assumption].
  unfold tq_out_plane.
  assert (od*tq_out_h s+oh<tq_out_d s*tq_out_h s) by nia;nia.
Qed.

(** The phase class of that output is [ph]. *)
Lemma tb_position_phase : forall t ph n,ph<8 -> n<tb_slots s g -> tq_pos_phase s (tb_position s g t ph n)=ph.
Proof.
  intros t ph n Ph N.
  destruct (tb_position_coordinates t ph n Ph N) as [_ [Pd [Ph' [Pw _]]]].
  destruct (tb_phase_residues s ph F Ph) as [Rd [Rh [Rw E]]].
  unfold tq_pos_phase;rewrite Pd,Ph',Pw,(tbs_step_d s F),(tbs_step_h s F),(tbs_step_w s F).
  rewrite (tc_mod_eq _ 2 (tb_tile_plane s g t) (tq_phase_rd s ph)) by lia.
  rewrite (tc_mod_eq _ 2 (tb_slot_qh s g t n) (tq_phase_rh s ph)) by lia.
  rewrite (tc_mod_eq _ 2 (tb_slot_qw s n) (tq_phase_rw s ph)) by lia.
  lia.
Qed.
End Position.

(** ** The value premises reach the caller-layout view of the packed weights *)
Lemma tb_view_valid : forall s w,tc_words_valid w -> tc_words_valid (tb_weight_view s w).
Proof. intros s w V i;apply V. Qed.
Lemma tb_view_small : forall s w,tc_words_small w -> tc_words_small (tb_weight_view s w).
Proof. intros s w V i;apply V. Qed.
Lemma tb_view_normal : forall s w,tc_words_normal w -> tc_words_normal (tb_weight_view s w).
Proof. intros s w V i;apply V. Qed.

(** ** One output *)
Open Scope Z_scope.
Definition tb_left_words s (x:nat->Z) b p ph st := map (fun c=>tb_a_word s x b p ph (8*st+c)) (seq 0 8).
Definition tb_right_words s (w:nat->Z) oc ph st := map (fun k=>tb_b_word s w oc ph (8*st+k)) (seq 0 8).
Theorem tb_step_input_exact : forall s g w x t ph n0 m0 st seed row col,(row<16)%nat -> (col<8)%nat ->
  tb_step_input s g w x t ph n0 m0 st seed row col=
  {|mma_tf32_left:=tb_left_words s x (tb_tile_batch s g t) (tb_position s g t ph (n0+row)) ph st;
    mma_tf32_right:=tb_right_words s w (tb_tile_channel s g t (m0+col)) ph st;
    mma_tf32_accumulator:=seed|}.
Proof.
  intros s g w x t ph n0 m0 st seed row col Row Col;unfold tb_step_input,ptx_mma_input;f_equal.
  - unfold tb_left_words;apply map_ext_in;intros c Hc;apply in_seq in Hc.
    unfold tb_a_register,ptx_a_lane,ptx_a_register.
    pose proof (Nat.div_mod row 8 ltac:(lia));pose proof (Nat.mod_upper_bound row 8 ltac:(lia)).
    pose proof (Nat.div_mod c 4 ltac:(lia));pose proof (Nat.mod_upper_bound c 4 ltac:(lia)).
    assert (Hr:(row/8<2)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
    assert (Hc4:(c/4<2)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
    rewrite (tc_div_eq ((row mod 8)*4+c mod 4) 4 (row mod 8) (c mod 4)) by lia.
    rewrite (tc_mod_eq ((row mod 8)*4+c mod 4) 4 (row mod 8) (c mod 4)) by lia.
    rewrite (tc_mod_eq (row/8+2*(c/4)) 2 (c/4) (row/8)) by lia.
    rewrite (tc_div_eq (row/8+2*(c/4)) 2 (c/4) (row/8)) by lia.
    f_equal;[f_equal;lia|lia].
  - unfold tb_right_words;apply map_ext_in;intros k Hk;apply in_seq in Hk.
    unfold tb_b_register,ptx_b_lane,ptx_b_register.
    pose proof (Nat.div_mod k 4 ltac:(lia));pose proof (Nat.mod_upper_bound k 4 ltac:(lia)).
    rewrite (tc_div_eq (col*4+k mod 4) 4 col (k mod 4)) by lia.
    rewrite (tc_mod_eq (col*4+k mod 4) 4 col (k mod 4)) by lia.
    replace (8*st+(k mod 4+4*(k/4)))%nat with (8*st+k)%nat by lia;reflexivity.
Qed.

(** The A100 instances below are checked by conversion against the profile theorems; the
    budget recursion is compared by its arguments, never unfolded (#561). *)
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].
Section Output.
Variable s:tq_shape.
Variable g:tb_geometry.
Variables w x:nat->Z.
Variables t ph n0 m0 row col:nat.
Hypothesis ShapeValid:tb_shape_validb s=true.
Hypothesis GeometryValid:tb_geometry_validb s g=true.
Let F:=tb_shape_validb_facts s ShapeValid.
Let Shape:=tq_shape_validb_facts s (tbs_valid s F).
Hypothesis WeightsValid:tc_words_valid w.
Hypothesis InputsValid:tc_words_valid x.
Hypothesis WeightsSmall:tc_words_small w.
Hypothesis InputsSmall:tc_words_small x.
Hypothesis WeightsNormal:tc_words_normal w.
Hypothesis InputsNormal:tc_words_normal x.
Hypothesis Phase:(ph<8)%nat.
Hypothesis Row:(row<16)%nat.
Hypothesis Col:(col<8)%nat.
Let n:=(n0+row)%nat.
Let m:=(m0+col)%nat.
Hypothesis Slot:(n<tb_slots s g)%nat.
Let b:=tb_tile_batch s g t.
Let p:=tb_position s g t ph n.
Let oc:=tb_tile_channel s g t m.
Let wv:=tb_weight_view s w.

Definition tb_pair_term j := tq_term_units s wv x b oc p (tb_term s ph j).
Lemma tb_pair_operands : forall j,
  mma_tf32_operandb (tb_a_word s x b p ph j)=true /\ mma_tf32_operandb (tb_b_word s w oc ph j)=true /\
  tc_units (tb_a_word s x b p ph j)*tc_units (tb_b_word s w oc ph j)=tb_pair_term j.
Proof.
  intros j;unfold tb_a_word,tb_b_word,tb_pair_term,tq_term_units,tq_weight_word,tq_input_word;fold wv.
  destruct tc_zero_operand as [Zo Zu].
  set (k:=tb_term s ph j).
  destruct (tc_small_operand_raw (wv (tq_weight_index s oc k)) (tb_view_valid s w WeightsValid _)
    (tb_view_small s w WeightsSmall _) (tb_view_normal s w WeightsNormal _)) as [Wo _].
  destruct (tq_insideb s p k) eqn:Inside.
  - destruct (tc_small_operand_raw _ (InputsValid (tq_input_index s b p k)) (InputsSmall _) (InputsNormal _)) as [Xo _].
    split;[exact Xo|split;[exact Wo|apply Z.mul_comm]].
  - split;[exact Zo|split;[exact Wo|unfold tc_units at 1;rewrite Zu;lia]].
Qed.

Lemma tb_pair_products : forall st,
  mma_tf32_products (tb_left_words s x b p ph st) (tb_right_words s w oc ph st)=
  Some (map (fun c=>tb_pair_term (8*st+c)) (seq 0 8)).
Proof.
  intros st;unfold tb_left_words,tb_right_words.
  rewrite (tc_products_map (fun c=>tb_a_word s x b p ph (8*st+c)) (fun c=>tb_b_word s w oc ph (8*st+c))).
  - f_equal;apply map_ext;intros c;destruct (tb_pair_operands (8*st+c)) as [_ [_ E]];exact E.
  - intros c _;destruct (tb_pair_operands (8*st+c)) as [A [B _]];split;assumption.
Qed.

Definition tb_pair st := (tb_left_words s x b p ph st,tb_right_words s w oc ph st).
Lemma tb_chain_products_steps : forall count,
  mma_tf32_chain_products (map tb_pair (seq 0 count))=
  Some (concat (map (fun st=>map (fun c=>tb_pair_term (8*st+c)) (seq 0 8)) (seq 0 count))).
Proof.
  intros count;induction count;[reflexivity|].
  rewrite seq_S,!map_app,concat_app.
  apply mma_tf32_chain_products_app;[exact IHcount|].
  cbn [map];unfold tb_pair;rewrite mma_tf32_chain_products_cons;rewrite tb_pair_products;
    cbn [mma_tf32_chain_products concat];rewrite ?app_nil_r;reflexivity.
Qed.

Definition tb_step_terms :=
  concat (map (fun st=>map (fun c=>tb_pair_term (8*st+c)) (seq 0 8)) (seq 0 (tb_steps s ph))).

(** A present term of the output is a term of its phase. *)
Lemma tb_units_phase : forall k,(k<tq_terms s)%nat ->
  (if tq_phase_termb s ph k then tq_term_units s wv x b oc p k else 0)=tq_term_units s wv x b oc p k.
Proof.
  intros k K;destruct (tq_phase_termb s ph k) eqn:P;[reflexivity|].
  unfold tq_term_units;destruct (tq_insideb s p k) eqn:Inside;[|reflexivity].
  pose proof (tq_inside_phase_term s Shape p k Inside) as Q.
  unfold p in Q;rewrite (tb_position_phase s g ShapeValid GeometryValid t ph n Phase Slot) in Q;congruence.
Qed.
Lemma tb_steps_sum : forall f:nat->Z,
  zsum (tb_steps s ph) (fun st=>zsum 8 (fun c=>f (8*st+c)%nat))=zsum (8*tb_steps s ph) f.
Proof.
  intros f;rewrite Nat.mul_comm,zsum_mul;apply zsum_ext;intros i _;apply zsum_ext;intros c _;f_equal;lia.
Qed.
Lemma tb_sum_identity : mma_tf32_sum tb_step_terms=tq_ideal s wv x b oc p.
Proof.
  unfold tb_step_terms;rewrite mma_tf32_sum_concat.
  rewrite (zsum_ext _ _ (fun st=>zsum 8 (fun c=>tb_pair_term (8*st+c)))) by (intros;apply mma_tf32_sum_map).
  rewrite (tb_steps_sum tb_pair_term);unfold tb_pair_term.
  rewrite (tb_term_zsum s ph ShapeValid (tq_term_units s wv x b oc p)).
  unfold tq_ideal;apply zsum_ext;intros k K;apply tb_units_phase,K.
Qed.
Lemma tb_abs_identity : mma_tf32_abs_sum tb_step_terms=tq_norm s wv x b oc p.
Proof.
  unfold tb_step_terms;rewrite mma_tf32_abs_sum_concat.
  rewrite (zsum_ext _ _ (fun st=>zsum 8 (fun c=>Z.abs (tb_pair_term (8*st+c))))) by (intros;apply mma_tf32_abs_sum_map).
  rewrite (tb_steps_sum (fun j=>Z.abs (tb_pair_term j)));unfold tb_pair_term.
  rewrite (tb_term_zsum s ph ShapeValid (fun k=>Z.abs (tq_term_units s wv x b oc p k))).
  unfold tq_norm;apply zsum_ext;intros k K.
  rewrite <-(tb_units_phase k K) at 2;destruct (tq_phase_termb s ph k);reflexivity.
Qed.

Lemma tb_term_bound : forall k,Z.abs (tq_term_units s wv x b oc p k)<=2^410.
Proof.
  intros k;unfold tq_term_units,tq_weight_word,tq_input_word.
  destruct (tq_insideb s p k) eqn:Inside;[|cbn;lia].
  destruct (tc_small_units (wv (tq_weight_index s oc k)) (tb_view_valid s w WeightsValid (tq_weight_index s oc k))
    (tb_view_small s w WeightsSmall _)) as [uw [Uw Bw]].
  destruct (tc_small_units _ (InputsValid (tq_input_index s b p k)) (InputsSmall _)) as [ux [Ux Bx]].
  unfold tc_units;rewrite Uw,Ux;rewrite Z.abs_mul.
  change (2^410) with (2^205*2^205);apply Z.mul_le_mono_nonneg;lia.
Qed.
Lemma tb_norm_bound : tq_norm s wv x b oc p<=tc_norm_limit.
Proof.
  unfold tq_norm;pose proof (tqs_terms _ Shape) as Terms.
  assert (Each:zsum (tq_terms s) (fun k=>Z.abs (tq_term_units s wv x b oc p k))<=zsum (tq_terms s) (fun _=>2^410))
    by (apply zsum_le;intros k _;apply tb_term_bound).
  assert (Const:forall q,zsum q (fun _=>2^410)=Z.of_nat q*2^410) by (induction q;[reflexivity|rewrite zsum_succ,IHq;lia]).
  rewrite Const in Each;unfold tc_norm_limit.
  assert (Z.of_nat (tq_terms s)*2^410<=4096*2^410) by (apply Z.mul_le_mono_nonneg_r;lia).
  change (2^423) with (8192*2^410);lia.
Qed.

Lemma tb_native_chain_pairs : forall native steps seed final,
  tb_native_chain native s g w x t ph n0 m0 row col steps seed final ->
  native_pairs_chain native (map tb_pair steps) seed final.
Proof.
  intros native steps seed final Chain;induction Chain;cbn;[constructor|].
  econstructor;[|exact IHChain].
  rewrite (tb_step_input_exact s g w x t ph n0 m0 st seed row col Row Col) in H;exact H.
Qed.
Lemma tb_pairs_native_chain : forall native steps seed final,
  native_pairs_chain native (map tb_pair steps) seed final ->
  tb_native_chain native s g w x t ph n0 m0 row col steps seed final.
Proof.
  intros native steps;induction steps as [|st rest IH];intros seed final Chain;cbn in Chain.
  - inversion Chain as [seed0 E0 E1|];subst final;constructor.
  - inversion Chain as [|lhs rhs rest0 seed0 middle final0 Here Later E0 E1 E2];subst.
    econstructor;[|apply IH;exact Later].
    rewrite (tb_step_input_exact s g w x t ph n0 m0 st seed row col Row Col);exact Here.
Qed.
Lemma tb_pair_lengths : forall steps,Forall (fun pair=>List.length (fst pair)=8%nat) (map tb_pair steps).
Proof.
  intros steps;apply Forall_forall;intros pair Member;apply in_map_iff in Member as [st [<- _]].
  cbn [fst tb_pair];unfold tb_left_words;rewrite length_map,length_seq;reflexivity.
Qed.
Lemma tb_steps_count : (List.length (map tb_pair (seq 0 (tb_steps s ph)))<=tc_chain_limit)%nat.
Proof.
  rewrite length_map,length_seq,(tb_steps_eq s ph ShapeValid);unfold tc_chain_limit.
  destruct (tq_steps_bound s ph Shape);lia.
Qed.

(** Main per-output theorem: the chain of the output's block-tap steps. *)
Theorem tb_output_error_at : forall params,tc_profile_admissible params -> forall native value,
  mma_tf32_numerical_conformance params native ->
  tb_native_chain native s g w x t ph n0 m0 row col (seq 0 (tb_steps s ph)) 0 value ->
  exists units,floating_finite_units Binary32 value=Some units /\
  Z.abs (mma_tf32_seed_scale*units-tq_ideal s wv x b oc p)<=
    tc_budget params (tb_steps s ph*mma_tf32_rounding_allowances params) (tq_norm s wv x b oc p).
Proof.
  intros params Admissible native value Conforming Chain.
  pose proof (tb_native_chain_pairs native _ 0 value Chain) as Pairs.
  pose proof (tb_chain_products_steps (tb_steps s ph)) as Products;fold tb_step_terms in Products.
  assert (Norm:mma_tf32_abs_sum tb_step_terms<=tc_norm_limit) by (rewrite tb_abs_identity;exact tb_norm_bound).
  destruct (native_pairs_chain_error_at params Admissible native _ value tb_step_terms Conforming Pairs (tb_pair_lengths _)
    Products tb_steps_count Norm) as [units [Units Bound]].
  rewrite length_map,length_seq,tb_sum_identity,tb_abs_identity in Bound.
  exists units;split;[exact Units|exact Bound].
Qed.
Theorem tb_output_exists_at : forall params,tc_profile_admissible params -> forall native,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  exists value,tb_native_chain native s g w x t ph n0 m0 row col (seq 0 (tb_steps s ph)) 0 value.
Proof.
  intros params Admissible native Conforming Responds.
  pose proof (tb_chain_products_steps (tb_steps s ph)) as Products;fold tb_step_terms in Products.
  assert (Norm:mma_tf32_abs_sum tb_step_terms<=tc_norm_limit) by (rewrite tb_abs_identity;exact tb_norm_bound).
  destruct (native_pairs_chain_exists_at params Admissible native _ tb_step_terms Conforming Responds (tb_pair_lengths _)
    Products tb_steps_count Norm) as [value Chain].
  exists value;apply tb_pairs_native_chain;exact Chain.
Qed.
End Output.
Close Scope Z_scope.

(** ** Runs *)
Lemma tb_finite_choice3 : forall (P:nat->nat->nat->Z->Prop) a b c,
  (forall i j k,i<a -> j<b -> k<c -> exists v,P i j k v) -> exists V,forall i j k,i<a -> j<b -> k<c -> P i j k (V i j k).
Proof.
  intros P a b c;induction a;intros H;[exists (fun _ _ _=>0%Z);intros;lia|].
  destruct IHa as [V HV];[intros;apply H;lia|].
  destruct (tc_finite_choice (P a) b c (fun j k J K=>H a j k ltac:(lia) J K)) as [Va HVa].
  exists (fun i j k=>if Nat.eqb i a then Va j k else V i j k);intros i j k I J K.
  destruct (Nat.eqb_spec i a);[subst;apply HVa;assumption|apply HV;lia].
Qed.
Lemma tb_flat_map_nodup : forall (A B:Type) (f:A->list B) (l:list A),NoDup l -> (forall a,In a l -> NoDup (f a)) ->
  (forall a1 a2 y,In a1 l -> In a2 l -> In y (f a1) -> In y (f a2) -> a1=a2) -> NoDup (flat_map f l).
Proof.
  intros A B f l;induction l as [|a l IH];intros Nd Each Disjoint;[constructor|].
  inversion Nd as [|? ? NotIn Nd'];subst;cbn [flat_map].
  apply NoDup_app;[apply Each;left;reflexivity|apply IH;[exact Nd'|intros;apply Each;right;assumption|]|].
  - intros a1 a2 y A1 A2 Y1 Y2;apply (Disjoint a1 a2 y);[right|right|..];assumption.
  - intros y Here There;apply in_flat_map in There as [a2 [A2 Y2]].
    assert (a=a2) by (apply (Disjoint a a2 y);[left;reflexivity|right;exact A2|exact Here|exact Y2]).
    subst;contradiction.
Qed.
Lemma tb_map_flat_map : forall (A B C:Type) (g:B->C) (f:A->list B) l,map g (flat_map f l)=flat_map (fun a=>map g (f a)) l.
Proof. intros A B C g f l;induction l as [|a l IH];[reflexivity|cbn [flat_map];rewrite map_app,IH;reflexivity]. Qed.

Lemma tb_mixed_eq : forall N a q c r,a<N -> c<N -> q*N+a=r*N+c -> q=r /\ a=c.
Proof.
  intros N a q c r A C E.
  assert (Q:(q*N+a)/N=q) by (apply (tc_div_eq _ _ q a);lia).
  assert (R:(r*N+c)/N=r) by (apply (tc_div_eq _ _ r c);lia).
  assert (Ma:(q*N+a) mod N=a) by (apply (tc_mod_eq _ _ q a);lia).
  assert (Mc:(r*N+c) mod N=c) by (apply (tc_mod_eq _ _ r c);lia).
  rewrite E in Q,Ma;split;congruence.
Qed.

Section Runs.
Variable native:mma_tf32_dot->Z->Prop.
Variable s:tq_shape.
Variable g:tb_geometry.
Variables rows grid:nat.
Variables w x:nat->Z.
Hypothesis ShapeValid:tb_shape_validb s=true.
Hypothesis GeometryValid:tb_geometry_validb s g=true.
Hypothesis GridPositive:0<grid.
Let F:=tb_shape_validb_facts s ShapeValid.
Let Shape:=tq_shape_validb_facts s (tbs_valid s F).
Let Geo:=tb_geometry_validb_facts s g GeometryValid.
Let OC:=tq_out_channels s.
Let OP:=tq_out_plane s.
Let W:=tq_width s.
Let D:=tq_depth s.
Let HB:=tb_band g.
Let NB:=tb_bands s g.
Let OCB:=tb_ocb s.

(** Coordinates of an output index: row [r = b*OC + oc] and position [j]. *)
Definition tb_out_row idx := idx/OP.
Definition tb_out_pos idx := idx mod OP.
Definition tb_out_channel idx := tb_out_row idx mod OC.
Definition tb_out_batch idx := tb_out_row idx/OC.
Definition tb_out_od idx := tq_pos_d s (tb_out_pos idx).
Definition tb_out_oh idx := tq_pos_h s (tb_out_pos idx).
Definition tb_out_ow idx := tq_pos_w s (tb_out_pos idx).
(** Tile, phase, slot and tile channel of an output. *)
Definition tb_out_ph idx := ((tb_out_od idx mod 2)*2+tb_out_oh idx mod 2)*2+tb_out_ow idx mod 2.
Definition tb_out_tile idx :=
  ((tb_out_batch idx*OCB+tb_out_channel idx/64)*D+tb_out_od idx/2)*NB+(tb_out_oh idx/2)/HB.
Definition tb_out_n idx := ((tb_out_oh idx/2) mod HB)*W+tb_out_ow idx/2.
Definition tb_out_m idx := tb_out_channel idx mod 64.
Definition tb_out_block idx := tb_out_tile idx mod grid.
Definition tb_out_count idx := tb_out_tile idx/grid.

Lemma tb_positives : 0<D /\ 0<tq_height s /\ 0<W /\ 0<NB /\ 0<OCB /\ 0<HB /\ 0<OC /\ 0<OP.
Proof.
  destruct (tb_extents_positive s g ShapeValid GeometryValid) as [D0 [H0 [W0 [N0 O0]]]].
  pose proof (tbg_band s g Geo);pose proof (tqs_oc _ Shape);pose proof (tq_out_plane_positive s Shape).
  unfold D,W,NB,OCB,HB,OC,OP;repeat split;lia.
Qed.

(** ** Decomposition of a tile *)
Lemma tb_tile_decompose : forall t,
  t=((tb_tile_batch s g t*OCB+tb_tile_ocb s g t)*D+tb_tile_plane s g t)*NB+tb_tile_band s g t /\
  tb_tile_ocb s g t<OCB /\ tb_tile_plane s g t<D /\ tb_tile_band s g t<NB.
Proof.
  intros t;destruct tb_positives as [D0 [_ [_ [N0 [O0 _]]]]].
  unfold tb_tile_batch,tb_tile_ocb,tb_tile_plane,tb_tile_band;fold D NB OCB.
  rewrite <-!Nat.Div0.div_div.
  set (q1:=t/NB);set (q2:=q1/D);set (q3:=q2/OCB).
  pose proof (Nat.div_mod t NB ltac:(lia)) as E1;fold q1 in E1.
  pose proof (Nat.div_mod q1 D ltac:(lia)) as E2;fold q2 in E2.
  pose proof (Nat.div_mod q2 OCB ltac:(lia)) as E3;fold q3 in E3.
  split;[|split;[apply Nat.mod_upper_bound;lia|split;apply Nat.mod_upper_bound;lia]].
  lia.
Qed.
Lemma tb_tile_channel_bound : forall t m,m<64 -> tb_tile_channel s g t m<OC.
Proof.
  intros t m M;destruct (tb_tile_decompose t) as [_ [Ob _]].
  unfold tb_tile_channel,OC;rewrite (tbs_oc64 s F);fold OCB;nia.
Qed.

(** The output published at phase [ph], slot [n] and tile channel [m] of tile [t] recovers them. *)
Lemma tb_output_coordinates : forall t ph n m,ph<8 -> n<tb_slots s g -> m<64 ->
  let r:=tb_tile_batch s g t*OC+tb_tile_channel s g t m in
  let idx:=tq_output_index s r (tb_position s g t ph n) in
  tb_out_row idx=r /\ tb_out_pos idx=tb_position s g t ph n /\
  tb_out_tile idx=t /\ tb_out_ph idx=ph /\ tb_out_n idx=n /\ tb_out_m idx=m.
Proof.
  intros t ph n m Ph N M r idx.
  destruct tb_positives as [D0 [H0 [W0 [N0 [O0 [B0 [OC0 OP0]]]]]]].
  destruct (tb_position_coordinates s g ShapeValid GeometryValid t ph n Ph N) as [Pp [Pd [Phh [Pw [Pl [Qh Qw]]]]]].
  destruct (tb_phase_residues s ph F Ph) as [Rd [Rh [Rw Eph]]].
  destruct (tb_tile_decompose t) as [Dt [Ob [_ Bd]]].
  pose proof (tb_tile_channel_bound t m M) as Ch.
  set (p:=tb_position s g t ph n) in *;set (bt:=tb_tile_batch s g t) in *;set (ch:=tb_tile_channel s g t m) in *.
  unfold tq_output_index in idx;fold OP in idx,Pp.
  assert (Row:tb_out_row idx=r) by (unfold tb_out_row,idx;apply (tc_div_eq _ _ _ p);lia).
  assert (Pos:tb_out_pos idx=p) by (unfold tb_out_pos,idx;apply (tc_mod_eq _ _ r);lia).
  assert (Cn:tb_out_channel idx=ch) by (unfold tb_out_channel;rewrite Row;unfold r;apply (tc_mod_eq _ _ bt);lia).
  assert (Bt:tb_out_batch idx=bt) by (unfold tb_out_batch;rewrite Row;unfold r;apply (tc_div_eq _ _ _ ch);lia).
  assert (Cm:ch/64=tb_tile_ocb s g t /\ ch mod 64=m)
    by (unfold ch,tb_tile_channel;split;[apply (tc_div_eq _ _ _ m)|apply (tc_mod_eq _ _ (tb_tile_ocb s g t))];lia).
  assert (Od:tb_out_od idx/2=tb_tile_plane s g t /\ tb_out_od idx mod 2=tq_phase_rd s ph)
    by (unfold tb_out_od;rewrite Pos,Pd;split;[apply (tc_div_eq _ _ _ (tq_phase_rd s ph))|apply (tc_mod_eq _ _ (tb_tile_plane s g t))];lia).
  assert (Oh:tb_out_oh idx/2=tb_slot_qh s g t n /\ tb_out_oh idx mod 2=tq_phase_rh s ph)
    by (unfold tb_out_oh;rewrite Pos,Phh;split;[apply (tc_div_eq _ _ _ (tq_phase_rh s ph))|apply (tc_mod_eq _ _ (tb_slot_qh s g t n))];lia).
  assert (Ow:tb_out_ow idx/2=tb_slot_qw s n /\ tb_out_ow idx mod 2=tq_phase_rw s ph)
    by (unfold tb_out_ow;rewrite Pos,Pw;split;[apply (tc_div_eq _ _ _ (tq_phase_rw s ph))|apply (tc_mod_eq _ _ (tb_slot_qw s n))];lia).
  assert (Nq:n/W<HB) by (apply Nat.Div0.div_lt_upper_bound;unfold tb_slots in N;fold HB W in N;lia).
  assert (Qb:tb_slot_qh s g t n/HB=tb_tile_band s g t /\ tb_slot_qh s g t n mod HB=n/W)
    by (unfold tb_slot_qh;fold HB W;split;[apply (tc_div_eq _ _ _ (n/W))|apply (tc_mod_eq _ _ (tb_tile_band s g t))];lia).
  split;[exact Row|split;[exact Pos|split;[|split;[|split]]]].
  - unfold tb_out_tile;rewrite Bt,Cn,(proj1 Cm),(proj1 Od),(proj1 Oh),(proj1 Qb);symmetry;exact Dt.
  - unfold tb_out_ph;rewrite (proj2 Od),(proj2 Oh),(proj2 Ow);symmetry;exact Eph.
  - unfold tb_out_n;rewrite (proj1 Oh),(proj2 Qb),(proj1 Ow);unfold tb_slot_qw;fold W.
    pose proof (Nat.div_mod n W ltac:(lia));lia.
  - unfold tb_out_m;rewrite Cn;exact (proj2 Cm).
Qed.

(** The outputs of a tile, and their coordinates. *)
Lemma tb_tile_outputs_member : forall t V idx v,
  In (idx,v) (tb_tile_outputs s g rows t V) ->
  exists ph n m,ph<8 /\ n<tb_slots s g /\ m<64 /\ tb_tile_batch s g t*OC+tb_tile_channel s g t m<rows /\
  idx=tq_output_index s (tb_tile_batch s g t*OC+tb_tile_channel s g t m) (tb_position s g t ph n) /\ v=V ph n m.
Proof.
  intros t V idx v Member;unfold tb_tile_outputs in Member.
  apply in_flat_map in Member as [ph [Ph Member]];apply in_seq in Ph.
  apply in_flat_map in Member as [m [Mm Member]];apply in_seq in Mm.
  apply in_flat_map in Member as [n [Nn Member]];apply in_seq in Nn.
  destruct (Nat.ltb_spec (tb_tile_batch s g t*tq_out_channels s+tb_tile_channel s g t m) rows) as [Ar|];[|contradiction].
  destruct Member as [Same|[]];injection Same as <- <-.
  exists ph,n,m;unfold tb_channels in Mm;repeat split;try lia;reflexivity.
Qed.
Lemma tb_tile_outputs_coordinates : forall t V idx v,In (idx,v) (tb_tile_outputs s g rows t V) ->
  idx<rows*OP /\ tb_out_tile idx=t /\ v=V (tb_out_ph idx) (tb_out_n idx) (tb_out_m idx).
Proof.
  intros t V idx v Member.
  destruct (tb_tile_outputs_member t V idx v Member) as [ph [n [m [Ph [N [M [Ar [Idx Val]]]]]]]].
  destruct (tb_output_coordinates t ph n m Ph N M) as [_ [_ [Tile [Eph [En Em]]]]].
  destruct (tb_position_coordinates s g ShapeValid GeometryValid t ph n Ph N) as [Pp _].
  rewrite <-Idx in Tile,Eph,En,Em.
  split;[rewrite Idx;unfold tq_output_index;fold OP in Pp|-*;nia|split;[exact Tile|rewrite Val,Eph,En,Em;reflexivity]].
Qed.
Lemma tb_tile_outputs_nodup : forall t V,NoDup (map fst (tb_tile_outputs s g rows t V)).
Proof.
  intros t V;unfold tb_tile_outputs;set (bt:=tb_tile_batch s g t).
  set (E:=fun ph m n=>if Nat.ltb (bt*tq_out_channels s+tb_tile_channel s g t m) rows
    then [(tq_output_index s (bt*tq_out_channels s+tb_tile_channel s g t m) (tb_position s g t ph n),V ph n m)] else []).
  assert (Key:forall ph m n y,ph<8 -> m<64 -> n<tb_slots s g -> In y (map fst (E ph m n)) ->
    tb_out_ph y=ph /\ tb_out_m y=m /\ tb_out_n y=n).
  { intros ph m n y Ph M N Y;unfold E in Y.
    destruct (Nat.ltb _ rows);[|destruct Y].
    destruct Y as [<-|[]];cbn [fst].
    destruct (tb_output_coordinates t ph n m Ph N M) as [_ [_ [_ [Eph [En Em]]]]].
    split;[exact Eph|split;[exact Em|exact En]]. }
  change (NoDup (map fst (flat_map (fun ph=>flat_map (fun m=>flat_map (fun n=>E ph m n)
    (seq 0 (tb_slots s g))) (seq 0 tb_channels)) (seq 0 8)))).
  unfold tb_channels;rewrite tb_map_flat_map.
  apply tb_flat_map_nodup;[apply seq_NoDup| |].
  - intros ph Ph;apply in_seq in Ph;rewrite tb_map_flat_map.
    apply tb_flat_map_nodup;[apply seq_NoDup| |].
    + intros m Mm;apply in_seq in Mm;rewrite tb_map_flat_map.
      apply tb_flat_map_nodup;[apply seq_NoDup| |].
      * intros n _;unfold E;destruct (Nat.ltb _ rows);cbn;[constructor;[intros []|constructor]|constructor].
      * intros n1 n2 y N1 N2 Y1 Y2;apply in_seq in N1,N2.
        destruct (Key ph m n1 y ltac:(lia) ltac:(lia) ltac:(lia) Y1) as [_ [_ E1]].
        destruct (Key ph m n2 y ltac:(lia) ltac:(lia) ltac:(lia) Y2) as [_ [_ E2]];lia.
    + intros m1 m2 y M1 M2 Y1 Y2;apply in_seq in M1,M2.
      rewrite tb_map_flat_map in Y1,Y2;apply in_flat_map in Y1 as [n1 [N1 Y1]];apply in_flat_map in Y2 as [n2 [N2 Y2]].
      apply in_seq in N1,N2.
      destruct (Key ph m1 n1 y ltac:(lia) ltac:(lia) ltac:(lia) Y1) as [_ [E1 _]].
      destruct (Key ph m2 n2 y ltac:(lia) ltac:(lia) ltac:(lia) Y2) as [_ [E2 _]];lia.
  - intros ph1 ph2 y P1 P2 Y1 Y2;apply in_seq in P1,P2.
    rewrite tb_map_flat_map in Y1,Y2;apply in_flat_map in Y1 as [m1 [M1 Y1]];apply in_flat_map in Y2 as [m2 [M2 Y2]].
    apply in_seq in M1,M2.
    rewrite tb_map_flat_map in Y1,Y2;apply in_flat_map in Y1 as [n1 [N1 Y1]];apply in_flat_map in Y2 as [n2 [N2 Y2]].
    apply in_seq in N1,N2.
    destruct (Key ph1 m1 n1 y ltac:(lia) ltac:(lia) ltac:(lia) Y1) as [E1 _].
    destruct (Key ph2 m2 n2 y ltac:(lia) ltac:(lia) ltac:(lia) Y2) as [E2 _];lia.
Qed.

(** Every output belongs to a tile and is published by it. *)
Lemma tb_out_recover : forall idx,idx<rows*OP ->
  let t:=tb_out_tile idx in let ph:=tb_out_ph idx in let n:=tb_out_n idx in let m:=tb_out_m idx in
  t<tb_tiles s g rows /\ ph<8 /\ n<tb_slots s g /\ m<64 /\
  tb_tile_batch s g t*OC+tb_tile_channel s g t m=tb_out_row idx /\ tb_out_row idx<rows /\
  tb_position s g t ph n=tb_out_pos idx /\ tb_out_batch idx=tb_tile_batch s g t /\ tb_out_channel idx=tb_tile_channel s g t m.
Proof.
  intros idx Bound t ph n m.
  destruct tb_positives as [D0 [H0 [W0 [N0 [O0 [B0 [OC0 OP0]]]]]]].
  pose proof (tbg_height s g Geo) as HE;fold HB NB in HE.
  set (r:=tb_out_row idx);set (j:=tb_out_pos idx).
  assert (Jl:j<OP) by (unfold j,tb_out_pos;apply Nat.mod_upper_bound;lia).
  assert (Rl:r<rows) by (unfold r,tb_out_row;apply Nat.Div0.div_lt_upper_bound;lia).
  set (b:=tb_out_batch idx);set (oc:=tb_out_channel idx).
  assert (Rd:r=b*OC+oc) by (unfold b,oc,tb_out_batch,tb_out_channel;fold r;pose proof (Nat.div_mod r OC ltac:(lia));lia).
  assert (Ocl:oc<OC) by (unfold oc,tb_out_channel;apply Nat.mod_upper_bound;lia).
  pose proof (tbs_oc64 s F) as O64;fold OC OCB in O64.
  set (ocb:=oc/64).
  assert (Od:oc=64*ocb+m) by (unfold ocb,m,tb_out_m;fold oc;pose proof (Nat.div_mod oc 64 ltac:(lia));lia).
  assert (Ml:m<64) by (unfold m,tb_out_m;apply Nat.mod_upper_bound;lia).
  assert (Obl:ocb<OCB) by (unfold ocb;apply Nat.Div0.div_lt_upper_bound;lia).
  destruct (tq_pos_ranges s Shape j Jl) as [Pd [Ph Pw]].
  rewrite (tbs_out_d s F) in Pd;rewrite (tbs_out_h s F) in Ph;rewrite (tbs_out_w s F) in Pw.
  set (od:=tq_pos_d s j) in *;set (oh:=tq_pos_h s j) in *;set (ow:=tq_pos_w s j) in *.
  assert (Jd:j=(od*tq_out_h s+oh)*tq_out_w s+ow).
  { pose proof (tqx_out _ _ _ _ _ (tqs_h _ Shape));pose proof (tqx_out _ _ _ _ _ (tqs_w _ Shape)).
    unfold od,oh,ow,tq_pos_d,tq_pos_h,tq_pos_w.
    pose proof (Nat.div_mod j (tq_out_w s) ltac:(lia));pose proof (Nat.div_mod (j/tq_out_w s) (tq_out_h s) ltac:(lia));nia. }
  set (qd:=od/2);set (qh:=oh/2);set (qw:=ow/2);set (rd:=od mod 2);set (rh:=oh mod 2);set (rw:=ow mod 2).
  assert (Rdl:rd<2) by (apply Nat.mod_upper_bound;lia);assert (Rhl:rh<2) by (apply Nat.mod_upper_bound;lia);
    assert (Rwl:rw<2) by (apply Nat.mod_upper_bound;lia).
  assert (OdE:od=2*qd+rd) by (apply Nat.div_mod;lia);assert (OhE:oh=2*qh+rh) by (apply Nat.div_mod;lia);
    assert (OwE:ow=2*qw+rw) by (apply Nat.div_mod;lia).
  assert (Qdl:qd<D) by (unfold D;lia);assert (Qhl:qh<tq_height s) by lia;assert (Qwl:qw<W) by (unfold W;lia).
  set (band:=qh/HB).
  assert (Bdl:band<NB) by (unfold band;apply Nat.Div0.div_lt_upper_bound;lia).
  assert (QhE:qh=HB*band+qh mod HB) by (unfold band;apply Nat.div_mod;lia).
  assert (Qml:qh mod HB<HB) by (apply Nat.mod_upper_bound;lia).
  assert (Phd:ph=(rd*2+rh)*2+rw) by reflexivity.
  assert (Phl:ph<8) by lia.
  assert (Nd:n=(qh mod HB)*W+qw) by reflexivity.
  assert (Nl:n<tb_slots s g).
  { unfold tb_slots;fold HB W;rewrite Nd;assert ((qh mod HB+1)*W<=HB*W) by (apply Nat.mul_le_mono_r;lia);nia. }
  assert (Td:t=((b*OCB+ocb)*D+qd)*NB+band) by reflexivity.
  destruct (tb_tile_decompose t) as [Dt [Tob [Tpl Tbd]]].
  assert (Inner:(ocb*D+qd)*NB+band<OCB*D*NB).
  { assert (ocb*D+qd<OCB*D) by (assert ((ocb+1)*D<=OCB*D) by (apply Nat.mul_le_mono_r;lia);nia).
    assert ((ocb*D+qd+1)*NB<=OCB*D*NB) by (apply Nat.mul_le_mono_r;lia);nia. }
  assert (TdE:t=b*(OCB*D*NB)+((ocb*D+qd)*NB+band)) by (rewrite Td;nia).
  assert (Same:tb_tile_batch s g t=b /\ tb_tile_ocb s g t=ocb /\ tb_tile_plane s g t=qd /\ tb_tile_band s g t=band).
  { assert (U:forall a1 a2 a3 a4 c1 c2 c3 c4,a2<OCB -> a3<D -> a4<NB -> c2<OCB -> c3<D -> c4<NB ->
      ((a1*OCB+a2)*D+a3)*NB+a4=((c1*OCB+c2)*D+c3)*NB+c4 -> a1=c1 /\ a2=c2 /\ a3=c3 /\ a4=c4).
    { intros a1 a2 a3 a4 c1 c2 c3 c4 A2 A3 A4 C2 C3 C4 E.
      destruct (tb_mixed_eq NB _ _ _ _ A4 C4 E) as [Q1 E4].
      destruct (tb_mixed_eq D _ _ _ _ A3 C3 Q1) as [Q2 E3].
      destruct (tb_mixed_eq OCB _ _ _ _ A2 C2 Q2) as [E1 E2].
      tauto. }
    destruct (U (tb_tile_batch s g t) (tb_tile_ocb s g t) (tb_tile_plane s g t) (tb_tile_band s g t) b ocb qd band
      Tob Tpl Tbd Obl Qdl Bdl) as [A1 [A2 [A3 A4]]];[rewrite <-Dt;exact Td|tauto]. }
  destruct Same as [SB [SO [SP SBd]]].
  assert (Ch:tb_tile_channel s g t m=oc) by (unfold tb_tile_channel;rewrite SO;lia).
  destruct (tb_phase_residues s ph F Phl) as [_ [_ [_ _]]].
  assert (Prd:tq_phase_rd s ph=rd /\ tq_phase_rh s ph=rh /\ tq_phase_rw s ph=rw).
  { unfold tq_phase_rd,tq_phase_rh,tq_phase_rw;rewrite (tbs_step_w s F),(tbs_step_h s F),Phd.
    rewrite (tc_div_eq ((rd*2+rh)*2+rw) 2 (rd*2+rh) rw) by lia.
    rewrite (tc_mod_eq ((rd*2+rh)*2+rw) 2 (rd*2+rh) rw) by lia.
    rewrite (tc_div_eq (rd*2+rh) 2 rd rh) by lia;rewrite (tc_mod_eq (rd*2+rh) 2 rd rh) by lia;tauto. }
  assert (Sq:tb_slot_qh s g t n=qh /\ tb_slot_qw s n=qw).
  { unfold tb_slot_qh,tb_slot_qw;fold HB W;rewrite SBd,Nd.
    rewrite (tc_div_eq ((qh mod HB)*W+qw) W (qh mod HB) qw) by lia.
    rewrite (tc_mod_eq ((qh mod HB)*W+qw) W (qh mod HB) qw) by lia;split;lia. }
  assert (Bl:b<tq_active_batches s rows).
  { unfold tq_active_batches;fold OC;apply (Nat.lt_le_trans _ ((r+OC)/OC));
      [rewrite (tc_div_eq (r+OC) OC (b+1) oc) by lia;lia|apply Nat.Div0.div_le_mono;lia]. }
  split;[|split;[exact Phl|split;[exact Nl|split;[exact Ml|split;[|split;[exact Rl|split;[|split]]]]]]].
  - unfold tb_tiles,tb_tiles_per_batch;fold OCB D NB.
    rewrite TdE;assert ((b+1)*(OCB*D*NB)<=tq_active_batches s rows*(OCB*D*NB)) by (apply Nat.mul_le_mono_r;lia);nia.
  - rewrite SB,Ch;fold OC;lia.
  - unfold tb_position;rewrite SP,(proj1 Prd),(proj1 (proj2 Prd)),(proj2 (proj2 Prd)),(proj1 Sq),(proj2 Sq).
    fold j;rewrite Jd,OdE,OhE,OwE;reflexivity.
  - rewrite SB;reflexivity.
  - rewrite Ch;reflexivity.
Qed.
Lemma tb_tile_outputs_complete : forall idx V,idx<rows*OP ->
  tb_out_tile idx<tb_tiles s g rows /\
  In (idx,V (tb_out_ph idx) (tb_out_n idx) (tb_out_m idx)) (tb_tile_outputs s g rows (tb_out_tile idx) V).
Proof.
  intros idx V Bound.
  destruct (tb_out_recover idx Bound) as [T [Ph [N [M [R [Rl [P _]]]]]]].
  destruct tb_positives as [_ [_ [_ [_ [_ [_ [OC0 OP0]]]]]]].
  split;[exact T|].
  unfold tb_tile_outputs.
  apply in_flat_map;exists (tb_out_ph idx);split;[apply in_seq;lia|].
  apply in_flat_map;exists (tb_out_m idx);split;[apply in_seq;unfold tb_channels;lia|].
  apply in_flat_map;exists (tb_out_n idx);split;[apply in_seq;lia|].
  fold OC;rewrite R,P.
  destruct (Nat.ltb_spec (tb_out_row idx) rows);[|lia].
  left;f_equal;unfold tq_output_index,tb_out_row,tb_out_pos;fold OP;pose proof (Nat.div_mod idx OP ltac:(lia));lia.
Qed.

(** ** Reachable states *)
Record tb_run_inv (state:tg_state) : Prop := {
  tbi_outside:forall bid,~bid<grid -> tg_progress state bid=0;
  tbi_bound:forall bid,bid<grid -> tg_progress state bid<=tb_block_count s g rows grid bid;
  tbi_nodup:NoDup (map fst (tg_log state));
  tbi_sound:forall idx v,In (idx,v) (tg_log state) -> idx<rows*OP /\
    tb_out_count idx<tg_progress state (tb_out_block idx) /\
    exists V,tb_tile_values native s g rows w x (tb_out_tile idx) V /\ v=V (tb_out_ph idx) (tb_out_n idx) (tb_out_m idx);
  tbi_complete:forall idx,idx<rows*OP -> tb_out_count idx<tg_progress state (tb_out_block idx) ->
    exists v,In (idx,v) (tg_log state)}.
Lemma tb_initial_inv : tb_run_inv tg_initial.
Proof. constructor;cbn;intros;try lia;try constructor;try contradiction. Qed.

Lemma tb_block_tile_block : forall bid c,bid<grid -> (tc_block_tile grid bid c) mod grid=bid /\ (tc_block_tile grid bid c)/grid=c.
Proof. intros bid c B;unfold tc_block_tile;split;[apply (tc_mod_eq _ _ c bid)|apply (tc_div_eq _ _ c bid)];lia. Qed.
Lemma tb_block_count_bound : forall bid c,bid<grid -> tc_block_tile grid bid c<tb_tiles s g rows -> c<tb_block_count s g rows grid bid.
Proof.
  intros bid c B T;unfold tb_block_count,tc_block_tile in *.
  destruct (Nat.ltb_spec bid (tb_tiles s g rows));[|lia].
  apply (Nat.lt_le_trans _ ((c*grid+grid)/grid));[rewrite (Nat.div_add_l c grid grid) by lia;rewrite Nat.div_same by lia;lia|].
  apply Nat.Div0.div_le_mono;lia.
Qed.
Lemma tb_out_block_bound : forall idx,tb_out_block idx<grid.
Proof. intros;apply Nat.mod_upper_bound;lia. Qed.
Lemma tb_out_tile_decomposition : forall idx,tc_block_tile grid (tb_out_block idx) (tb_out_count idx)=tb_out_tile idx.
Proof. intros;unfold tc_block_tile,tb_out_block,tb_out_count;pose proof (Nat.div_mod (tb_out_tile idx) grid ltac:(lia));lia. Qed.

Theorem tb_step_inv : forall action state next,tb_run_inv state ->
  tb_step native s g rows grid w x action state next -> tb_run_inv next.
Proof.
  intros action state next Inv Step;destruct Step as [bid state V B t Tile Values].
  set (c:=tg_progress state bid) in *.
  destruct (tb_block_tile_block bid c B) as [TB TC];fold t in TB,TC.
  assert (CB:c<tb_block_count s g rows grid bid) by (apply tb_block_count_bound;assumption).
  assert (Prog:forall bid',tg_set_progress (tg_progress state) bid (S c) bid'=
    if Nat.eqb bid' bid then S c else tg_progress state bid') by reflexivity.
  constructor;cbn [tg_progress tg_log].
  - intros bid' Out;rewrite Prog;destruct (Nat.eqb_spec bid' bid) as [E|N];[rewrite E in Out;contradiction|apply (tbi_outside _ Inv);assumption].
  - intros bid' B';rewrite Prog;destruct (Nat.eqb_spec bid' bid) as [E|N];[rewrite E;lia|apply (tbi_bound _ Inv);assumption].
  - rewrite map_app,map_rev;apply NoDup_app.
    + apply NoDup_rev,tb_tile_outputs_nodup.
    + apply (tbi_nodup _ Inv).
    + intros idx Fresh Old.
      apply in_rev in Fresh;apply in_map_iff in Fresh as [[i v] [E Fresh]];cbn in E;subst i.
      apply in_map_iff in Old as [[i v'] [E Old]];cbn in E;subst i.
      destruct (tb_tile_outputs_coordinates t V idx v Fresh) as [_ [OT _]].
      destruct (tbi_sound _ Inv idx v' Old) as [_ [Count _]].
      unfold tb_out_block,tb_out_count in Count;rewrite OT,TB,TC in Count;lia.
  - intros idx v Member;apply in_app_or in Member as [Fresh|Old].
    + apply in_rev in Fresh.
      destruct (tb_tile_outputs_coordinates t V idx v Fresh) as [Bound [OT Val]].
      split;[exact Bound|split].
      * rewrite Prog;unfold tb_out_block,tb_out_count;rewrite OT,TB,TC,Nat.eqb_refl;lia.
      * exists V;rewrite OT;split;[exact Values|exact Val].
    + destruct (tbi_sound _ Inv idx v Old) as [Bound [Count Rel]];split;[exact Bound|split;[|exact Rel]].
      rewrite Prog;destruct (Nat.eqb_spec (tb_out_block idx) bid) as [E|N];[|exact Count].
      rewrite E in Count;fold c in Count;lia.
  - intros idx Bound Count;rewrite Prog in Count.
    destruct (Nat.eqb_spec (tb_out_block idx) bid) as [E|N].
    + destruct (Nat.eq_dec (tb_out_count idx) c) as [Same|Other].
      * destruct (tb_tile_outputs_complete idx V Bound) as [_ Member].
        assert (OT:tb_out_tile idx=t) by (rewrite <-tb_out_tile_decomposition,E,Same;reflexivity).
        rewrite OT in Member;exists (V (tb_out_ph idx) (tb_out_n idx) (tb_out_m idx));apply in_or_app;left;apply (proj1 (in_rev _ _)),Member.
      * destruct (tbi_complete _ Inv idx Bound) as [v Old];[rewrite E;fold c;lia|].
        exists v;apply in_or_app;right;exact Old.
    + destruct (tbi_complete _ Inv idx Bound Count) as [v Old];exists v;apply in_or_app;right;exact Old.
Qed.
Theorem tb_run_inv_preserved : forall actions state final,tb_run_inv state ->
  tb_run native s g rows grid w x actions state final -> tb_run_inv final.
Proof. intros actions state final Inv Run;induction Run;[exact Inv|apply IHRun;eapply tb_step_inv;eassumption]. Qed.

(** A finished state publishes every output exactly once. *)
Theorem tb_finished_permutation : forall state,tb_run_inv state -> tb_finished s g rows grid state ->
  Permutation (map fst (tg_log state)) (seq 0 (rows*OP)).
Proof.
  intros state Inv Done;apply NoDup_Permutation;[apply (tbi_nodup _ Inv)|apply seq_NoDup|].
  intros idx;split.
  - intros Member;apply in_map_iff in Member as [[i v] [E Member]];cbn in E;subst i.
    destruct (tbi_sound _ Inv idx v Member) as [Bound _];apply in_seq;lia.
  - intros Member;apply in_seq in Member as [_ Bound];cbn in Bound.
    destruct (tb_tile_outputs_complete idx (fun _ _ _=>0%Z) Bound) as [Tile _].
    rewrite <-tb_out_tile_decomposition in Tile.
    pose proof (tb_block_count_bound _ _ (tb_out_block_bound idx) Tile) as CB.
    rewrite <-(Done (tb_out_block idx) (tb_out_block_bound idx)) in CB.
    destruct (tbi_complete _ Inv idx Bound CB) as [v Member];apply in_map_iff;exists (idx,v);split;[reflexivity|exact Member].
Qed.
(** Publication: one word per output [tq_output_index s r p], and nothing else. *)
Theorem tb_finished_outputs : forall state,tb_run_inv state -> tb_finished s g rows grid state ->
  NoDup (map fst (tg_log state)) /\
  (forall r p,r<rows -> p<OP -> exists v,In (tq_output_index s r p,v) (tg_log state)) /\
  (forall idx v,In (idx,v) (tg_log state) -> exists r p,r<rows /\ p<OP /\ idx=tq_output_index s r p).
Proof.
  intros state Inv Done;pose proof (tb_finished_permutation state Inv Done) as Perm.
  destruct tb_positives as [_ [_ [_ [_ [_ [_ [_ OP0]]]]]]].
  split;[exact (tbi_nodup _ Inv)|split].
  - intros r p R P.
    assert (In (tq_output_index s r p) (map fst (tg_log state))) as Listed
      by (apply (Permutation_in _ (Permutation_sym Perm)),in_seq;unfold tq_output_index;fold OP;nia).
    apply in_map_iff in Listed as [[i v] [E Member]];cbn in E;subst i;exists v;exact Member.
  - intros idx v Member;destruct (tbi_sound _ Inv idx v Member) as [Bound _].
    exists (idx/OP),(idx mod OP);split;[apply Nat.Div0.div_lt_upper_bound;lia|split;[apply Nat.mod_upper_bound;lia|]].
    unfold tq_output_index;fold OP;pose proof (Nat.div_mod idx OP ltac:(lia));lia.
Qed.

(** ** Progress under the device premises and the value premises *)
Variable params:mma_tf32_parameters.
Hypothesis Admissible:tc_profile_admissible params.
Hypothesis Conforming:mma_tf32_numerical_conformance params native.
Hypothesis Responds:mma_tf32_native_responds_at params native.
Hypothesis WeightsValid:tc_words_valid w.
Hypothesis InputsValid:tc_words_valid x.
Hypothesis WeightsSmall:tc_words_small w.
Hypothesis InputsSmall:tc_words_small x.
Hypothesis WeightsNormal:tc_words_normal w.
Hypothesis InputsNormal:tc_words_normal x.

Theorem tb_values_exist : forall t,exists V,tb_tile_values native s g rows w x t V.
Proof.
  intros t;unfold tb_tile_values.
  destruct (tb_finite_choice3 (fun ph n m v=>
    tb_native_chain native s g w x t ph (16*(n/16)) (8*(m/8)) (n mod 16) (m mod 8) (seq 0 (tb_steps s ph)) 0%Z v)
    8 (tb_slots s g) tb_channels) as [V HV].
  - intros ph n m Ph N M.
    assert (En:(16*(n/16)+n mod 16)%nat=n) by (pose proof (Nat.div_mod n 16 ltac:(lia));lia).
    exact (tb_output_exists_at s g w x t ph (16*(n/16)) (8*(m/8)) (n mod 16) (m mod 8) ShapeValid GeometryValid
      WeightsValid InputsValid WeightsSmall InputsSmall WeightsNormal InputsNormal Ph
      ltac:(apply Nat.mod_upper_bound;lia) ltac:(apply Nat.mod_upper_bound;lia) ltac:(rewrite En;exact N)
      params Admissible native Conforming Responds).
  - exists V;intros ph n m Ph N M _;apply HV;assumption.
Qed.

Lemma tb_count_tile : forall bid c,bid<grid -> c<tb_block_count s g rows grid bid -> tc_block_tile grid bid c<tb_tiles s g rows.
Proof.
  intros bid c B C;unfold tb_block_count,tc_block_tile in *.
  destruct (Nat.ltb_spec bid (tb_tiles s g rows)) as [T|T];[|lia].
  assert (c*grid<=tb_tiles s g rows-bid+grid-1-grid).
  { assert (c+1<=(tb_tiles s g rows-bid+grid-1)/grid) by lia.
    assert ((c+1)*grid<=(tb_tiles s g rows-bid+grid-1)/grid*grid) by (apply Nat.mul_le_mono_r;lia).
    pose proof (Nat.div_mod (tb_tiles s g rows-bid+grid-1) grid ltac:(lia)).
    pose proof (Nat.mod_upper_bound (tb_tiles s g rows-bid+grid-1) grid ltac:(lia));nia. }
  lia.
Qed.
Theorem tb_maximal_finished : forall state,tb_run_inv state ->
  (forall action next,~tb_step native s g rows grid w x action state next) -> tb_finished s g rows grid state.
Proof.
  intros state Inv Stuck bid B.
  destruct (Nat.eq_dec (tg_progress state bid) (tb_block_count s g rows grid bid)) as [E|N];[exact E|exfalso].
  pose proof (tbi_bound _ Inv bid B) as Bound.
  assert (Less:tg_progress state bid<tb_block_count s g rows grid bid) by lia.
  destruct (tb_values_exist (tc_block_tile grid bid (tg_progress state bid))) as [V Values].
  apply (Stuck bid _ (TbStep native s g rows grid w x bid state V B (tb_count_tile bid _ B Less) Values)).
Qed.

Definition tb_work state := tg_nsum grid (fun bid=>tb_block_count s g rows grid bid-tg_progress state bid).
Lemma tb_step_work : forall action state next,tb_run_inv state ->
  tb_step native s g rows grid w x action state next -> tb_work next<tb_work state.
Proof.
  intros action state next Inv Step;destruct Step as [bid state V B t Tile Values];unfold tb_work;cbn [tg_progress].
  pose proof (tb_block_count_bound bid _ B Tile) as CB.
  apply (tg_nsum_lt grid _ _ bid);[|exact B|].
  - intros bid' B';unfold tg_set_progress;destruct (Nat.eqb_spec bid' bid) as [->|N1];lia.
  - unfold tg_set_progress;rewrite Nat.eqb_refl;lia.
Qed.
Theorem tb_finished_run_exists : forall state,tb_run_inv state ->
  exists actions final,tb_run native s g rows grid w x actions state final /\ tb_finished s g rows grid final.
Proof.
  intros state Inv.
  remember (tb_work state) as k eqn:Work;revert state Inv Work.
  induction k as [k IH] using (well_founded_induction lt_wf);intros state Inv Work.
  destruct (tc_all_or_open (fun bid _=>tg_progress state bid=tb_block_count s g rows grid bid) grid 1
    (fun bid _=>Nat.eq_dec _ _)) as [All|[bid [z [B [Z Open]]]]].
  - exists [],state;split;[constructor|intros bid B;exact (All bid 0 B ltac:(lia))].
  - pose proof (tbi_bound _ Inv bid B) as Bound.
    assert (Less:tg_progress state bid<tb_block_count s g rows grid bid) by lia.
    destruct (tb_values_exist (tc_block_tile grid bid (tg_progress state bid))) as [V Values].
    pose proof (TbStep native s g rows grid w x bid state V B (tb_count_tile bid _ B Less) Values) as Step.
    set (next:={|tg_progress:=tg_set_progress (tg_progress state) bid (S (tg_progress state bid));
      tg_log:=rev (tb_tile_outputs s g rows (tc_block_tile grid bid (tg_progress state bid)) V)++tg_log state|}) in Step.
    destruct (IH (tb_work next) ltac:(rewrite Work;exact (tb_step_work _ _ _ Inv Step)) next
      (tb_step_inv _ _ _ Inv Step) eq_refl) as [actions [final [Run Finished]]].
    exists (bid::actions),final;split;[econstructor;[exact Step|exact Run]|exact Finished].
Qed.
End Runs.

(** ** Runs from the initial state *)
Theorem tb_finished_run_exists_initial : forall native s g rows grid w x,
  tb_shape_validb s=true -> tb_geometry_validb s g=true -> 0<grid ->
  forall params,tc_profile_admissible params -> mma_tf32_numerical_conformance params native ->
  mma_tf32_native_responds_at params native ->
  tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x -> tc_words_normal w -> tc_words_normal x ->
  exists actions final,tb_run native s g rows grid w x actions tg_initial final /\ tb_finished s g rows grid final.
Proof.
  intros native s g rows grid w x ShapeValid GeometryValid GridPositive params Admissible Conforming Responds Wv Xv Ws Xs Wn Xn.
  exact (tb_finished_run_exists native s g rows grid w x ShapeValid GeometryValid GridPositive params Admissible Conforming Responds
    Wv Xv Ws Xs Wn Xn tg_initial ltac:(apply tb_initial_inv;assumption)).
Qed.
Theorem tb_maximal_finished_initial : forall native s g rows grid w x,
  tb_shape_validb s=true -> tb_geometry_validb s g=true -> 0<grid ->
  forall params,tc_profile_admissible params -> mma_tf32_numerical_conformance params native ->
  mma_tf32_native_responds_at params native ->
  tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x -> tc_words_normal w -> tc_words_normal x ->
  forall actions state,tb_run native s g rows grid w x actions tg_initial state ->
  (forall action next,~tb_step native s g rows grid w x action state next) -> tb_finished s g rows grid state.
Proof.
  intros native s g rows grid w x ShapeValid GeometryValid GridPositive params Admissible Conforming Responds Wv Xv Ws Xs Wn Xn
    actions state Run Stuck.
  exact (tb_maximal_finished native s g rows grid w x ShapeValid GeometryValid GridPositive params Admissible Conforming Responds
    Wv Xv Ws Xs Wn Xn state (tb_run_inv_preserved native s g rows grid w x ShapeValid GeometryValid GridPositive actions tg_initial
      state ltac:(apply tb_initial_inv;assumption) Run) Stuck).
Qed.
Theorem tb_finished_publication : forall native s g rows grid w x,
  tb_shape_validb s=true -> tb_geometry_validb s g=true -> 0<grid ->
  forall actions state,tb_run native s g rows grid w x actions tg_initial state -> tb_finished s g rows grid state ->
  NoDup (map fst (tg_log state)) /\
  (forall r p,r<rows -> p<tq_out_plane s -> exists v,In (tq_output_index s r p,v) (tg_log state)) /\
  (forall idx v,In (idx,v) (tg_log state) -> exists r p,r<rows /\ p<tq_out_plane s /\ idx=tq_output_index s r p).
Proof.
  intros native s g rows grid w x ShapeValid GeometryValid GridPositive actions state Run Done.
  exact (tb_finished_outputs native s g rows grid w x ShapeValid GeometryValid GridPositive state
    (tb_run_inv_preserved native s g rows grid w x ShapeValid GeometryValid GridPositive actions tg_initial state
      ltac:(apply tb_initial_inv;assumption) Run) Done).
Qed.

(** * Output relation of the native TF32 machine (#366).
    For a guarded tile, the native chain and the declared source chain meet at
    the same exact ideal of TF32 products, so their FP32 words are within
    [tc_output_budget] units of [2^-149]. A tile that fails the guard publishes
    the source word itself. The device premise
    [a100_mma_tf32_numerical_conformance] is an explicit hypothesis. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaTerms Tf32MmaChain Tf32MmaOperands Tf32MmaOutput Tf32MmaRuns.
From Kcert.Analyses.numerics Require Import Tf32SourceChain.
Import ListNotations.
Open Scope Z_scope.

(** Per-output budget in FP32 units of [2^-149]. *)
Definition tc_output_budget s w x b oc j :=
  budget_ceil (tf32_source_budget (tc_terms s) (tc_norm s w x b oc j)+
    tc_a100_budget (tc_steps s*10) (tc_norm s w x b oc j)) mma_tf32_seed_scale.
(** The A100 instances below are checked by conversion against the profile theorems; the
    budget recursion is compared by its arguments, never unfolded (#561). *)
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].
(** The budget of a TF32 m16n8k8 profile (#561); the A100 budget above is its A100 instance. *)
Definition tc_output_budget_at params s w x b oc j :=
  budget_ceil (tf32_source_budget (tc_terms s) (tc_norm s w x b oc j)+
    tc_budget params (tc_steps s*mma_tf32_rounding_allowances params) (tc_norm s w x b oc j)) mma_tf32_seed_scale.
Lemma tc_output_budget_profile : forall s w x b oc j,
  tc_output_budget s w x b oc j=tc_output_budget_at a100_mma_tf32_envelope_parameters s w x b oc j.
Proof. reflexivity. Qed.
(** The published word equals the source word, or both are finite and within the budget. *)
Definition tc_output_related (budget:Z) (source native:Z) :=
  native=source \/ exists us un,floating_finite_units Binary32 source=Some us /\
    floating_finite_units Binary32 native=Some un /\ Z.abs (us-un)<=budget.

Lemma tc_prefix_sum_zsum : forall p n,tf32_prefix_sum p n=zsum n p.
Proof. intros p n;induction n;[reflexivity|cbn [tf32_prefix_sum];rewrite IHn,zsum_succ;reflexivity]. Qed.
Lemma tc_prefix_abs_zsum : forall p n,tf32_prefix_abs p n=zsum n (fun i=>Z.abs (p i)).
Proof. intros p n;induction n;[reflexivity|cbn [tf32_prefix_abs];rewrite IHn,zsum_succ;reflexivity]. Qed.

(** The source chain of a guarded output is finite and within the sequential budget. *)
Lemma tc_guarded_source_error : forall s w x b n0 wp row p,
  tc_shape_validb s=true -> tc_words_valid w -> tc_words_valid x -> tc_guardb s w x b n0=true ->
  (wp<tc_warps s)%nat -> (row<16)%nat -> (p<tc_tile s)%nat -> (n0+p<tc_out_length s)%nat ->
  exists us,floating_finite_units Binary32 (tc_source_value s w x b (16*wp+row) (n0+p))=Some us /\
  Z.abs (mma_tf32_seed_scale*us-tc_ideal s w x b (16*wp+row) (n0+p))<=
    tf32_source_budget (tc_terms s) (tc_norm s w x b (16*wp+row) (n0+p)).
Proof.
  intros s w x b n0 wp row p ShapeValid WeightsValid InputsValid Guard Warp Row Position Active.
  pose proof (tc_shape_validb_facts s ShapeValid) as Shape.
  set (a:=fun t=>tc_weight_word s w (16*wp+row) t);set (c:=fun t=>tc_input_word s x b (n0+p) t).
  assert (Units:forall t,(t<tc_terms s)%nat ->
    floating_finite_units Binary32 (a t)=Some (tc_units (a t)) /\ floating_finite_units Binary32 (c t)=Some (tc_units (c t))).
  { intros t T;split.
    - unfold a,tc_weight_word;apply tc_small_word_units;[apply WeightsValid|].
      apply (tc_guard_weights s w x b n0 wp row p Guard Warp Row Position Active).
      pose proof (tcs_oc16 _ Shape);unfold tc_terms in *;nia.
    - unfold c,tc_input_word;apply tc_small_word_units;[apply InputsValid|].
      pose proof (tcs_kernel _ Shape);pose proof (tcs_tile _ Shape);pose proof (tcs_length _ Shape).
      unfold tc_out_length in Active.
      replace (n0+p+t mod tc_kernel s)%nat with (n0+(p+t mod tc_kernel s))%nat by lia.
      apply (tc_guard_inputs s w x b n0 wp row p Guard Warp Row Position Active).
      + apply Nat.Div0.div_lt_upper_bound;unfold tc_terms in T;lia.
      + pose proof (Nat.mod_upper_bound t (tc_kernel s) ltac:(lia));unfold tc_window;lia.
      + pose proof (Nat.mod_upper_bound t (tc_kernel s) ltac:(lia));lia. }
  assert (Norm:tf32_prefix_abs (fun t=>(tc_units (a t)*tc_units (c t))%Z) (tc_terms s)<=tf32_source_norm_limit).
  { rewrite tc_prefix_abs_zsum.
    pose proof (tc_norm_bound s w x b n0 wp row p ShapeValid WeightsValid InputsValid Guard Warp Row Position Active) as N.
    unfold tc_norm,tc_term_units in N;unfold a,c;unfold tf32_source_norm_limit,tc_norm_limit in *;lia. }
  destruct (tf32_chain_error a c (fun t=>tc_units (a t)) (fun t=>tc_units (c t)) (tc_terms s) Units
    ltac:(pose proof (tcs_terms _ Shape);unfold tf32_source_step_limit;lia) Norm) as [us [Units' Bound]].
  exists us;split.
  - unfold tf32_chain_word in Units';unfold tc_source_value;exact Units'.
  - rewrite tc_prefix_sum_zsum,tc_prefix_abs_zsum in Bound;unfold tc_ideal,tc_norm,tc_term_units.
    unfold mma_tf32_seed_scale;exact Bound.
Qed.

(** Guarded outputs: the native word is within the output budget of the source word. *)
Theorem tc_guarded_output_related_at : forall params,tc_profile_admissible params -> forall s w x b n0 wp row p native value,
  tc_shape_validb s=true -> tc_words_valid w -> tc_words_valid x -> tc_guardb s w x b n0=true ->
  (wp<tc_warps s)%nat -> (row<16)%nat -> (p<tc_tile s)%nat -> (n0+p<tc_out_length s)%nat ->
  mma_tf32_numerical_conformance params native ->
  tc_native_chain native s w x b n0 wp (p/8) row (p mod 8) (seq 0 (tc_steps s)) 0 value ->
  tc_output_related (tc_output_budget_at params s w x b (16*wp+row) (n0+p)) (tc_source_value s w x b (16*wp+row) (n0+p)) value.
Proof.
  intros params Admissible s w x b n0 wp row p native value ShapeValid WeightsValid InputsValid Guard Warp Row Position Active Conforming Chain;right.
  destruct (tc_guarded_output_error_at s w x b n0 wp row p ShapeValid WeightsValid InputsValid Guard Warp Row Position Active
    params Admissible native value Conforming Chain) as [un [Un NativeBound]].
  destruct (tc_guarded_source_error s w x b n0 wp row p ShapeValid WeightsValid InputsValid Guard Warp Row Position Active)
    as [us [Us SourceBound]].
  exists us,un;split;[exact Us|split;[exact Un|]].
  unfold tc_output_budget_at.
  exact (mma_tf32_source_endpoint_budget _ us un _ _ SourceBound NativeBound).
Qed.
Theorem tc_guarded_output_related : forall s w x b n0 wp row p native value,
  tc_shape_validb s=true -> tc_words_valid w -> tc_words_valid x -> tc_guardb s w x b n0=true ->
  (wp<tc_warps s)%nat -> (row<16)%nat -> (p<tc_tile s)%nat -> (n0+p<tc_out_length s)%nat ->
  a100_mma_tf32_numerical_conformance native ->
  tc_native_chain native s w x b n0 wp (p/8) row (p mod 8) (seq 0 (tc_steps s)) 0 value ->
  tc_output_related (tc_output_budget s w x b (16*wp+row) (n0+p)) (tc_source_value s w x b (16*wp+row) (n0+p)) value.
Proof. exact (tc_guarded_output_related_at _ a100_tc_profile_admissible). Qed.

(** Every value a warp may publish is related to its source word. *)
Theorem tc_warp_values_related_at : forall params,tc_profile_admissible params -> forall native s rows w x tile wp value row p,
  mma_tf32_numerical_conformance params native -> tc_shape_validb s=true -> tc_words_valid w -> tc_words_valid x -> 
  tc_warp_values native s rows w x tile wp value -> (wp<tc_warps s)%nat -> (row<16)%nat -> (p<tc_tile s)%nat ->
  (tc_tile_batch s tile*tc_out_channels s+16*wp+row<rows)%nat -> (tc_tile_start s tile+p<tc_out_length s)%nat ->
  tc_output_related
    (tc_output_budget_at params s w x (tc_tile_batch s tile) (16*wp+row) (tc_tile_start s tile+p))
    (tc_source_value s w x (tc_tile_batch s tile) (16*wp+row) (tc_tile_start s tile+p)) (value row p).
Proof.
  intros params Admissible native s rows w x tile wp value row p Conforming ShapeValid WeightsValid InputsValid Values Warp Row Position Ar Aj.
  specialize (Values row p Row Position Ar Aj).
  destruct (tc_guardb s w x (tc_tile_batch s tile) (tc_tile_start s tile)) eqn:Guard.
  - exact (tc_guarded_output_related_at params Admissible s w x _ _ wp row p native _ ShapeValid WeightsValid InputsValid Guard Warp Row Position Aj
      Conforming Values).
  - left;exact Values.
Qed.
Theorem tc_warp_values_related : forall native s rows w x tile wp value row p,
  a100_mma_tf32_numerical_conformance native -> tc_shape_validb s=true -> tc_words_valid w -> tc_words_valid x -> 
  tc_warp_values native s rows w x tile wp value -> (wp<tc_warps s)%nat -> (row<16)%nat -> (p<tc_tile s)%nat ->
  (tc_tile_batch s tile*tc_out_channels s+16*wp+row<rows)%nat -> (tc_tile_start s tile+p<tc_out_length s)%nat ->
  tc_output_related
    (tc_output_budget s w x (tc_tile_batch s tile) (16*wp+row) (tc_tile_start s tile+p))
    (tc_source_value s w x (tc_tile_batch s tile) (16*wp+row) (tc_tile_start s tile+p)) (value row p).
Proof. exact (tc_warp_values_related_at _ a100_tc_profile_admissible). Qed.

Lemma tc_log_word_in : forall log idx v,NoDup (map fst log) -> In (idx,v) log -> tc_log_word log idx=Some v.
Proof.
  induction log as [|[i u] log IH];intros idx v Distinct Member;[destruct Member|].
  cbn [map fst] in Distinct;apply NoDup_cons_iff in Distinct as [Fresh Distinct].
  cbn [tc_log_word];destruct Member as [Same|Member].
  - injection Same as -> ->;rewrite Nat.eqb_refl;reflexivity.
  - destruct (Nat.eqb_spec i idx) as [->|Other];[|exact (IH idx v Distinct Member)].
    exfalso;apply Fresh,in_map_iff;exists (idx,v);split;[reflexivity|exact Member].
Qed.

(** A finished reachable state publishes exactly one word per output, related to its source word. *)
Theorem tc_finished_outputs_related_at : forall params,tc_profile_admissible params -> forall native s rows grid w x state,
  mma_tf32_numerical_conformance params native -> tc_shape_validb s=true -> (0<grid)%nat ->
  tc_words_valid w -> tc_words_valid x -> 
  tc_run_inv native s rows grid w x state -> tc_finished s rows grid state ->
  forall idx,(idx<rows*tc_out_length s)%nat ->
  let r:=(idx/tc_out_length s)%nat in let b:=(r/tc_out_channels s)%nat in let oc:=(r mod tc_out_channels s)%nat in
  let j:=(idx mod tc_out_length s)%nat in
  exists v,tc_log_word (tc_log state) idx=Some v /\
    tc_output_related (tc_output_budget_at params s w x b oc j) (tc_source_value s w x b oc j) v.
Proof.
  intros params Admissible native s rows grid w x state Conforming ShapeValid GridPositive WeightsValid InputsValid Inv Done idx Bound r b oc j.
  pose proof (tc_shape_validb_facts s ShapeValid) as Shape.
  pose proof (tc_finished_permutation native s rows grid w x ShapeValid GridPositive state Inv Done) as Perm.
  assert (In idx (map fst (tc_log state))) as Listed by (apply (Permutation_in _ (Permutation_sym Perm)),in_seq;lia).
  apply in_map_iff in Listed as [[i v] [E Member]];cbn in E;subst i.
  exists v;split;[exact (tc_log_word_in _ _ _ (tci_nodup _ _ _ _ _ _ _ Inv) Member)|].
  destruct (tci_sound _ _ _ _ _ _ _ Inv idx v Member) as [_ [_ [V [Values ->]]]].
  destruct (tc_warp_outputs_complete s rows grid ShapeValid GridPositive idx V Bound) as [_ [Warp Out]].
  destruct (tc_warp_outputs_member s rows grid GridPositive _ _ V _ _ Out) as [row [p [Row [P [Ar [Aj [Idx Val]]]]]]].
  rewrite Val.
  set (bt:=tc_tile_batch s (tc_out_tile s idx)) in *;set (n0:=tc_tile_start s (tc_out_tile s idx)) in *.
  set (wp:=tc_out_warp s idx) in *.
  pose proof (tcs_oc16 _ Shape) as O16.
  assert (Hoc:(16*wp+row<tc_out_channels s)%nat) by (unfold tc_warps in Warp;pose proof (Nat.Div0.mul_div_le (tc_out_channels s) 16);lia).
  unfold tc_output_index in Idx.
  assert (R:r=(bt*tc_out_channels s+16*wp+row)%nat).
  { unfold r;rewrite Idx;apply (tc_div_eq _ _ _ (n0+p));[lia|nia]. }
  assert (J:j=(n0+p)%nat).
  { unfold j;rewrite Idx;apply (tc_mod_eq _ _ (bt*tc_out_channels s+16*wp+row));[lia|nia]. }
  assert (B:b=bt) by (unfold b;rewrite R;apply (tc_div_eq _ _ bt (16*wp+row));[lia|nia]).
  assert (O:oc=(16*wp+row)%nat) by (unfold oc;rewrite R;apply (tc_mod_eq _ _ bt);[lia|nia]).
  rewrite B,O,J.
  exact (tc_warp_values_related_at params Admissible native s rows w x _ _ V row p Conforming ShapeValid WeightsValid InputsValid Values Warp Row P Ar Aj).
Qed.
Theorem tc_finished_outputs_related : forall native s rows grid w x state,
  a100_mma_tf32_numerical_conformance native -> tc_shape_validb s=true -> (0<grid)%nat ->
  tc_words_valid w -> tc_words_valid x -> 
  tc_run_inv native s rows grid w x state -> tc_finished s rows grid state ->
  forall idx,(idx<rows*tc_out_length s)%nat ->
  let r:=(idx/tc_out_length s)%nat in let b:=(r/tc_out_channels s)%nat in let oc:=(r mod tc_out_channels s)%nat in
  let j:=(idx mod tc_out_length s)%nat in
  exists v,tc_log_word (tc_log state) idx=Some v /\
    tc_output_related (tc_output_budget s w x b oc j) (tc_source_value s w x b oc j) v.
Proof. exact (tc_finished_outputs_related_at _ a100_tc_profile_admissible). Qed.

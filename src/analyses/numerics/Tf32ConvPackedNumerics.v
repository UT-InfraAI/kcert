(** * Output relation of the packed-slot TF32 convolution machine (#534).
    Each scalar output of an active packed slot is the native chain of its pair's one-slot tile of the generalized
    machine ([Tf32ConvPackedRuns.tgk_chain_unit]), so [Tf32ConvNumerics.tg_guarded_output_related] applies to it. A
    finished reachable device state publishes every active output once, the epilogue of a chain within
    [tg_output_budget] of its source chain; under small words every maximal packed run is such a state. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32ConvPacked.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaChain Tf32MmaOutput Tf32MmaRuns.
From Kcert.Analyses.tf32conv Require Import Tf32ConvShape Tf32ConvOutput Tf32ConvRuns Tf32ConvDischarge Tf32ConvPackedRuns.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics.
Import ListNotations.
Open Scope nat_scope.

(** The A100 instances below are checked by conversion against the profile theorems; the
    budget recursion is compared by its arguments, never unfolded (#561). *)
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].
Theorem tgk_finished_outputs_related_at : forall params,tc_profile_admissible params -> forall native s g rows grid w x e,
  tg_shape_validb s=true -> tg_geometry_validb s g=true -> 0<grid ->
  mma_tf32_numerical_conformance params native -> tc_words_valid w -> tc_words_valid x ->
  forall state,tgk_run_inv native s g rows grid w x e state -> tgk_finished s g rows grid state ->
  forall idx,idx<rows*tg_out_plane s ->
  let r:=idx/tg_out_plane s in let b:=r/tg_out_channels s in let oc:=r mod tg_out_channels s in
  let j:=idx mod tg_out_plane s in
  exists v,tc_log_word (tg_log state) idx=Some v /\ exists chain,v=tg_epilogue s e oc chain /\
    tc_output_related (tg_output_budget_at params s w x b oc j) (tg_source_chain s w x b oc j) chain.
Proof.
  intros params Admissible native s g rows grid w x e ShapeValid GeometryValid GridPositive Conforming WeightsValid InputsValid
    state Inv Done idx Bound r b oc j.
  destruct (tgk_counts_positive s g grid ShapeValid GeometryValid GridPositive) as [OC0 [OP0 [Mp [Sp [Mb0 _]]]]].
  pose proof (tgk_finished_permutation native s g rows grid w x e ShapeValid GeometryValid GridPositive state Inv Done) as Perm.
  assert (In idx (map fst (tg_log state))) as Listed by (apply (Permutation_in _ (Permutation_sym Perm)),in_seq;lia).
  apply in_map_iff in Listed as [[i v] [E Member]];cbn in E;subst i.
  exists v;split;[exact (tc_log_word_in _ _ _ (tgki_nodup _ _ _ _ _ _ _ _ _ Inv) Member)|].
  destruct (tgki_sound _ _ _ _ _ _ _ _ _ Inv idx v Member) as [_ [_ [V [Values ->]]]].
  set (t:=tgk_out_tile s g idx) in *.
  destruct (tgk_tile_outputs_complete s g rows grid ShapeValid GeometryValid GridPositive idx V Bound) as [Tile Out].
  fold t in Tile,Out.
  destruct (tgk_tile_outputs_member s g rows grid GridPositive _ _ _ _ Out) as [m [n [M [N [A [Ch [Ar [Idx Val]]]]]]]].
  rewrite Val.
  set (bt:=tgk_slot_batch s g t n) in *;set (ch:=tgk_tile_channel s g t m) in *;set (p:=tgk_slot_position s g t n) in *.
  set (OP:=tg_out_plane s) in *;set (OC:=tg_out_channels s) in *.
  assert (Pl:p<OP) by (unfold p,tgk_slot_position;apply Nat.mod_upper_bound;lia).
  unfold tg_output_index in Idx;fold OP in Idx.
  assert (R:r=bt*OC+ch) by (unfold r;rewrite Idx;apply (tc_div_eq _ _ _ p);lia).
  assert (J:j=p) by (unfold j;rewrite Idx;apply (tc_mod_eq _ _ (bt*OC+ch));lia).
  assert (B:b=bt) by (unfold b;rewrite R;apply (tc_div_eq _ _ bt ch);lia).
  assert (O:oc=ch) by (unfold oc;rewrite R;apply (tc_mod_eq _ _ bt);lia).
  rewrite B,O,J.
  specialize (Values m n M N A Ch Ar);cbv zeta in Values;fold bt ch p in Values.
  destruct (tgk_guardb s g rows w x t) eqn:Guard.
  - destruct Values as [chain [Chain Value]].
    exists chain;split;[exact Value|].
    set (t1:=tgk_unit_tile s bt p).
    destruct (tgk_unit_tile_facts s bt p ShapeValid Pl) as [UA [UB UP]];fold t1 in UA,UB,UP.
    pose proof (tgk_unit_guard s g rows grid w x GridPositive t n Guard N A) as UG;fold bt p t1 in UG.
    assert (En:8*(n/8)+n mod 8=n) by (pose proof (Nat.div_mod n 8 ltac:(lia));lia).
    pose proof (proj1 (tgk_chain_unit native s g rows w x t (16*(ch/16)) (8*(n/8)) (ch mod 16) (n mod 8) t1
      ltac:(apply Nat.mod_upper_bound;lia) ltac:(apply Nat.mod_upper_bound;lia)
      ltac:(intros st;rewrite En;apply tgk_unit_words;assumption) _ _ _) Chain) as Unit.
    pose proof (tg_guarded_output_related_at params Admissible s tgk_unit_geometry w x ShapeValid (tgk_unit_geometry_valid s) WeightsValid InputsValid
      native t1 ch 0 chain UG Ch ltac:(cbn;lia) UA
      (fun k K=>ltac:(eapply tgk_guard_weights;eassumption)) Conforming Unit) as Related.
    rewrite UB,UP in Related;exact Related.
  - exists (tg_source_chain s w x bt ch p);split;[exact Values|left;reflexivity].
Qed.
Theorem tgk_finished_outputs_related : forall native s g rows grid w x e,
  tg_shape_validb s=true -> tg_geometry_validb s g=true -> 0<grid ->
  a100_mma_tf32_numerical_conformance native -> tc_words_valid w -> tc_words_valid x ->
  forall state,tgk_run_inv native s g rows grid w x e state -> tgk_finished s g rows grid state ->
  forall idx,idx<rows*tg_out_plane s ->
  let r:=idx/tg_out_plane s in let b:=r/tg_out_channels s in let oc:=r mod tg_out_channels s in
  let j:=idx mod tg_out_plane s in
  exists v,tc_log_word (tg_log state) idx=Some v /\ exists chain,v=tg_epilogue s e oc chain /\
    tc_output_related (tg_output_budget s w x b oc j) (tg_source_chain s w x b oc j) chain.
Proof. exact (tgk_finished_outputs_related_at _ a100_tc_profile_admissible). Qed.

(** Under small words every maximal packed run is finished and publishes every active output once, as the
    epilogue of a native chain related to its source chain. *)
Theorem tgk_native_maximal_at : forall params,tc_profile_admissible params -> forall native s g rows grid w x e,
  tg_shape_validb s=true -> tg_geometry_validb s g=true -> 0<grid ->
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  tc_words_valid w -> tc_words_valid x -> tc_words_normal w -> tc_words_normal x -> tc_words_small w -> tc_words_small x ->
  forall actions state,
  tgk_run native s g rows grid w x e actions tg_initial state ->
  (forall action next,~tgk_step native s g rows grid w x e action state next) ->
  tgk_finished s g rows grid state /\
  forall idx,idx<rows*tg_out_plane s ->
  let r:=idx/tg_out_plane s in let b:=r/tg_out_channels s in let oc:=r mod tg_out_channels s in
  let j:=idx mod tg_out_plane s in
  exists v,tc_log_word (tg_log state) idx=Some v /\ exists chain,v=tg_epilogue s e oc chain /\
    tc_output_related (tg_output_budget_at params s w x b oc j) (tg_source_chain s w x b oc j) chain.
Proof.
  intros params Admissible native s g rows grid w x e ShapeValid GeometryValid GridPositive Conforming Responds WeightsValid InputsValid WeightsNormal InputsNormal W X
    actions state Run Stuck.
  pose proof (proj2 (tgk_run_discharged native s g rows grid w x e W X WeightsNormal InputsNormal actions tg_initial state) Run) as Guarded.
  pose proof (tgk_run_inv_preserved native s g rows grid w x e ShapeValid GeometryValid GridPositive actions tg_initial state
    (tgk_initial_inv native s g rows grid w x e GridPositive) Guarded) as Inv.
  assert (Done:tgk_finished s g rows grid state).
  { apply (tgk_maximal_finished native s g rows grid w x e ShapeValid GeometryValid GridPositive params Admissible Conforming Responds
      WeightsValid InputsValid state Inv).
    intros action next Step;apply (Stuck action next);apply (tgk_step_discharged native s g rows grid w x e W X WeightsNormal InputsNormal);exact Step. }
  split;[exact Done|].
  intros idx Idx;exact (tgk_finished_outputs_related_at params Admissible native s g rows grid w x e ShapeValid GeometryValid GridPositive Conforming
    WeightsValid InputsValid state Inv Done idx Idx).
Qed.
Theorem tgk_native_maximal : forall native s g rows grid w x e,
  tg_shape_validb s=true -> tg_geometry_validb s g=true -> 0<grid ->
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  tc_words_valid w -> tc_words_valid x -> tc_words_normal w -> tc_words_normal x -> tc_words_small w -> tc_words_small x ->
  forall actions state,
  tgk_run native s g rows grid w x e actions tg_initial state ->
  (forall action next,~tgk_step native s g rows grid w x e action state next) ->
  tgk_finished s g rows grid state /\
  forall idx,idx<rows*tg_out_plane s ->
  let r:=idx/tg_out_plane s in let b:=r/tg_out_channels s in let oc:=r mod tg_out_channels s in
  let j:=idx mod tg_out_plane s in
  exists v,tc_log_word (tg_log state) idx=Some v /\ exists chain,v=tg_epilogue s e oc chain /\
    tc_output_related (tg_output_budget s w x b oc j) (tg_source_chain s w x b oc j) chain.
Proof. exact (tgk_native_maximal_at _ a100_tc_profile_admissible). Qed.

From Kcert.Analyses.numerics Require Import SplitTf32ConvVirtual.
(** Complete publication of the three-component convolution machine, at every TF32 m16n8k8 profile the split
    chains accept ([t3_maximal_outputs_at], #577); [t3_maximal_outputs] is its A100 instance. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction SplitTf32Gemm SplitTf32Conv ConvTilePublication.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput Tf32MmaRuns Tf32MmaChain.
From Kcert.Analyses.tf32conv Require Import Tf32ConvRuns Tf32ConvShape Tf32ConvDischarge ConvTilePublication.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics SplitTf32ConvNumerics SplitTf32ConvRuns.
Import ListNotations.
Open Scope nat_scope.
Definition t3_published_word state idx := match tc_log_word (tg_log state) idx with Some word=>word | None=>0%Z end.

Lemma t3_class_channels : forall s,t3_classb s=true -> tg_out_channels s=64.
Proof.
 intros s Class;unfold t3_classb in Class;repeat rewrite Bool.andb_true_iff in Class.
 apply Nat.eqb_eq;tauto.
Qed.
Lemma t3_class_terms : forall s,t3_classb s=true -> tg_terms s<=sg_kact_limit.
Proof.
 intros s Class;unfold t3_classb in Class;repeat rewrite Bool.andb_true_iff in Class.
 apply Nat.leb_le;tauto.
Qed.
Lemma t3_tile_channel_identity : forall s g,t3_classb s=true -> t3_geometryb g=true ->
 forall tile m,tg_tile_channel s g tile m=m.
Proof.
 intros s g Class Geometry tile m;unfold tg_tile_channel,tg_tile_mblock,tg_mblocks.
 rewrite (t3_class_channels s Class),(t3_block_channels g Geometry).
 change ((tile mod 1)*64+m=m).
 rewrite Nat.mod_1_r;reflexivity.
Qed.

Theorem t3_finished_maximal : forall native s g rows grid w x state,
  0<grid -> tg_finished s g rows grid state -> forall action next,~t3_step native s g rows grid w x action state next.
Proof.
 intros native s g rows grid w x state Grid Finished action next Step.
 destruct Step as [bid state V B t Tile Values].
 unfold t in Tile;rewrite (Finished bid B) in Tile.
 pose proof (tg_block_count_bound s g rows grid Grid bid (tg_block_count s g rows grid bid) B Tile);lia.
Qed.

Theorem t3_maximal_outputs_at : forall params,sg_profile_admissible params -> forall native s g rows grid w x actions state,
 mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
 tg_shape_validb s=true -> tg_geometry_validb s g=true -> 0<grid ->
 t3_classb s=true -> t3_geometryb g=true ->
 tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 sw_words_split_normal w -> sw_words_split_normal x ->
 tg_terms s<=sg_kact_limit ->
 t3_run native s g rows grid w x actions tg_initial state ->
 (forall action next,~t3_step native s g rows grid w x action state next) ->
 forall idx,idx<rows*tg_out_plane s ->
 exists tile m n,
 tile=tg_out_tile s g idx /\ m<64 /\ n<tg_slots g /\
 tg_slot_activeb s g tile n=true /\ tg_slot_position s g tile n<tg_out_plane s /\
 idx=tg_output_index s (tg_tile_batch s g tile*tg_out_channels s+m) (tg_slot_position s g tile n) /\
 t3_native_related_at params s g w x tile m n (t3_published_word state idx) /\
 tc_output_related (t3_source_output_budget_at params s g w x tile m n)
  (tg_source_chain s w x (tg_tile_batch s g tile) m (tg_slot_position s g tile n)) (t3_published_word state idx).
Proof.
 intros params Admissible native s g rows grid w x actions state Conforming Responds Shape Geometry Grid Class Three WV XV WS XS WN XN Limit Run Stuck idx Bound.
 pose proof (cp_run_inv_preserved s g rows grid _ Shape Geometry Grid actions tg_initial state
   (cp_initial_inv s g rows grid _ Grid) Run) as Inv.
 pose proof (cp_maximal_finished s g rows grid _ Grid
   (t3_values_exist_at params Admissible native s g rows w x Three WV XV WS XS WN XN Limit Conforming Responds) state Inv Stuck) as Finished.
 pose proof (cp_finished_permutation s g rows grid _ Shape Geometry Grid state Inv Finished) as Perm.
 assert (Listed:In idx (map fst (tg_log state))).
 { apply (Permutation_in _ (Permutation_sym Perm)),in_seq;lia. }
 apply in_map_iff in Listed as [[i v] [E Member]];cbn in E;subst i.
 pose proof (tc_log_word_in _ _ _ (cpi_nodup s g rows grid _ state Inv) Member) as Log.
 assert (Published:t3_published_word state idx=v) by (unfold t3_published_word;rewrite Log;reflexivity).
 destruct (cpi_sound s g rows grid _ state Inv idx v Member) as [_ [_ [V [Values Val]]]].
 set (tile:=tg_out_tile s g idx) in *.
 destruct (tg_tile_outputs_complete s g rows grid Shape Geometry Grid idx V Bound) as [Tile Out].
 fold tile in Out,Tile.
 destruct (tg_tile_outputs_member s g rows grid Grid _ _ _ _ Out)
   as [m [n [M [N [Active [Ch [Row [Idx Value]]]]]]]].
 pose proof (Values m n M N Active Ch Row) as Chain.
 rewrite (t3_tile_channel_identity s g Class Three tile m) in Ch,Idx.
 pose proof (proj1 (tg_slot_position_coordinates s g rows grid (fun _=>0%Z) (fun _=>0%Z) (fun _=>0%Z)
   Shape Geometry Grid tile n Tile Active)) as Position.
 rewrite (t3_block_channels g Three) in M.
 assert (Equal:t3_published_word state idx=V m n) by (rewrite Published,Val;exact Value).
 assert (Related:t3_native_related_at params s g w x tile m n (t3_published_word state idx)).
 { rewrite Equal;exact (t3_native_output_error_at params Admissible s g w x tile m n native _ Three WV XV WS XS WN XN M N Limit Conforming Chain). }
 exists tile,m,n;split;[reflexivity|split;[exact M|split;[exact N|split;[exact Active|split;[exact Position|split;[exact Idx|split;[exact Related|]]]]]]].
 exact (t3_native_related_source_at params s g w x tile m n _ Shape Geometry WV XV WS XS WN XN Ch N Active Related).
Qed.
Theorem t3_maximal_outputs : forall native s g rows grid w x actions state,
 a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
 tg_shape_validb s=true -> tg_geometry_validb s g=true -> 0<grid ->
 t3_classb s=true -> t3_geometryb g=true ->
 tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 sw_words_split_normal w -> sw_words_split_normal x ->
 tg_terms s<=sg_kact_limit ->
 t3_run native s g rows grid w x actions tg_initial state ->
 (forall action next,~t3_step native s g rows grid w x action state next) ->
 forall idx,idx<rows*tg_out_plane s ->
 exists tile m n,
 tile=tg_out_tile s g idx /\ m<64 /\ n<tg_slots g /\
 tg_slot_activeb s g tile n=true /\ tg_slot_position s g tile n<tg_out_plane s /\
 idx=tg_output_index s (tg_tile_batch s g tile*tg_out_channels s+m) (tg_slot_position s g tile n) /\
 t3_native_related s g w x tile m n (t3_published_word state idx) /\
 tc_output_related (t3_source_output_budget s g w x tile m n)
  (tg_source_chain s w x (tg_tile_batch s g tile) m (tg_slot_position s g tile n)) (t3_published_word state idx).
Proof. exact (t3_maximal_outputs_at _ a100_sg_profile_admissible). Qed.

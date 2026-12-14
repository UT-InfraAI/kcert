(** Real completed runs of the guarded, guard-free, volume and fold
    machines. All the choices are finite, over the actual staged addresses. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32ConvContraction WgmmaTf32Contraction WgmmaConvContraction
  WgmmaConvVolume WgmmaConvUnguarded.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.numerics Require Import WgmmaConvNumerics WgmmaConvVolumeNumerics WgmmaConvPremised WgmmaFoldMachine.
From Kcert.Analyses.wgmma Require Import WgmmaResponseRuns WgmmaConvPlan
  WgmmaConvImages WgmmaConvFinishedCover WgmmaConvSchedule.
From Kcert.Numerics.output Require Import WgmmaStoreCover.
Import ListNotations.
Open Scope nat_scope.

Lemma wc_instruction_table native s plan t half a b :
  wgmma_tf32_native_responds native ->
  (forall m c st,m<64 -> c<tg_out_channels s -> st<tg_steps s ->
    wg_step_words_valid (wc_unit_plan plan (wc_unit_tile t half)) 0 a b m c st) ->
  exists v,forall m c,m<64 -> c<tg_out_channels s -> wcv_native_value native s plan t half a b v m c.
Proof.
  intros Responds Source.
  set (P:=fun m c word=>wg_native_chain native (wc_unit_plan plan (wc_unit_tile t half)) 0 a b m c (seq 0 (tg_steps s)) 0%Z word).
  assert (Each:forall m c,m<64 -> c<tg_out_channels s -> exists word,P m c word).
  { intros m c M C.
    assert (V:forall st,In st (seq 0 (tg_steps s)) ->
      wg_step_words_valid (wc_unit_plan plan (wc_unit_tile t half)) 0 a b m c st).
    { intros st St;apply in_seq in St;apply Source;lia. }
    destruct (wg_chain_responds _ _ _ _ _ _ _ _ Responds V 0%Z ltac:(change (0<=0<4294967296)%Z;lia))
      as [word [Chain _]]. exists word;exact Chain. }
  destruct (wg_finite_table _ _ _ Each) as [v All]. exists v;exact All.
Qed.

Lemma wc_raw_tile_ready native s grid w t half a_words :
  wgmma_tf32_native_responds native -> tc_words_valid a_words -> tc_words_valid w ->
  let plan:=wc_plan s grid 0 in exists a b v,
    wcv_staged_with s a_words plan w t half a b /\
    forall m c,m<64 -> c<tg_out_channels s -> wcv_native_value native s plan t half a b v m c.
Proof.
  intros Responds A W plan. destruct (wc_raw_images s grid a_words w t half) as [a [b Images]].
  destruct (wc_instruction_table native s plan t half a b Responds) as [v All].
  - intros m c st M C St k K;destruct (Images st St) as [Left Right].
    rewrite Left,Right by assumption;split;[apply A|apply wc_unit_b_valid,W].
  - exists a,b,v;auto.
Qed.

Lemma wc_guarded_tile_ready native s g rows grid w x t half :
  wgmma_tf32_native_responds native -> tc_words_valid x -> tc_words_valid w ->
  let plan:=wc_plan s grid 0 in exists a b v,wc_staged s g rows plan w x t half a b /\
    wc_unit_values native s g rows plan w x t half a b v.
Proof.
  intros Responds X W plan. destruct (wc_rounded_images s g rows grid w x t half) as [a [b Images]].
  destruct (wc_guardb s g rows w x t half) eqn:Guard.
  - destruct (wc_instruction_table native s plan t half a b Responds) as [v All].
    + intros m c st M C St;apply (wg_staged_step_valid (wc_unit_shape s) _ (wc_unit_a s g rows x t half)
        (wc_unit_b s w) _ _ _ _ _ _ (wc_unit_a_valid _ _ _ _ _ _ X) (wc_unit_b_valid _ _ W) Images M C).
      change (st<8*tg_steps s/8). rewrite Nat.mul_comm,Nat.div_mul by lia;exact St.
    + exists a,b,v;split;[exact Images|];intros m c batch M C Active Row;rewrite Guard;apply All;assumption.
  - exists a,b,(fun m c=>tg_source_chain s w x (wc_slot_batch s g t (64*half+m)) c
       (wc_slot_position s g t (64*half+m))).
    split;[exact Images|];intros m c batch M C Active Row;rewrite Guard;reflexivity.
Qed.

Theorem wc_planar_complete_run native free s g rows grid w x :
  wgmma_tf32_native_responds native -> tc_words_valid x -> tc_words_valid w ->
  wc_geometry_validb g=true -> tg_out_plane s=tg_out_h s*tg_out_w s ->
  0<grid -> 0<tg_out_channels s -> let plan:=wc_plan s grid 0 in exists acts final,
  wcx_run native free s g rows plan grid w x acts final /\ wc_schedule_exhausted (wc_tiles s g rows) grid final /\
  forall r p,r<rows -> p<tg_out_plane s -> exists word,In (tg_output_index s r p,word) (wc_log final).
Proof.
  intros Responds X W Geo Plane G OC plan.
  assert (Has:exists acts final,wcx_run native free s g rows plan grid w x acts final /\
    wc_schedule_exhausted (wc_tiles s g rows) grid final).
  { destruct free.
    - apply wc_schedule_from_tiles;[exact G|]. intros t h T H.
      destruct (wc_raw_tile_ready native s grid w t h (wc_unit_a s g rows x t h) Responds
        (wc_unit_a_valid _ _ _ _ _ _ X) W) as [a [b [v [Images All]]]].
      exists a,b,v;split;[exact Images|];intros m c M C _ _;apply All;assumption.
    - destruct (wc_schedule_from_tiles grid (wc_tiles s g rows) (wc_staged s g rows plan w x)
        (wc_unit_values native s g rows plan w x) (wc_unit_outputs s g rows) G)
        as [acts [final [Run Done]]].
      + intros t h T H;apply wc_guarded_tile_ready;assumption.
      + exists acts,final;split;[apply wc_publications_as_guarded_run;exact Run|exact Done]. }
  destruct Has as [acts [final [Run Done]]]. exists acts,final;split;[exact Run|];split;[exact Done|].
  exact (wc_planar_finished_covers _ _ _ _ _ _ _ _ _ _ _ Geo Plane G OC Run Done).
Qed.

Theorem wc_volume_complete_run native s rows grid w x :
  wgmma_tf32_native_responds native -> tc_words_valid x -> tc_words_valid w ->
  0<grid -> 0<tg_out_channels s -> let plan:=wc_plan s grid 0 in exists acts final,
  wcv_run native s rows plan grid w x acts wc_initial final /\ wc_schedule_exhausted (wcv_tiles s rows) grid final /\
  forall r p,r<rows -> p<tg_out_plane s -> exists word,In (tg_output_index s r p,word) (wc_log final).
Proof.
  intros Responds X W G OC plan. destruct (wc_schedule_from_tiles grid (wcv_tiles s rows)
    (wcv_staged s rows plan w x) (wcv_unit_values native s rows plan) (wcv_unit_outputs s rows) G)
    as [acts [final [Run Done]]].
  - intros t h T H. destruct (wc_raw_tile_ready native s grid w t h (wcv_unit_a s rows x t h) Responds
        (wcv_unit_a_valid _ _ _ _ _ X) W) as [a [b [v [Images All]]]].
    exists a,b,v;split;[exact Images|];intros m c M C _;apply All;assumption.
  - exists acts,final;split;[exact Run|];split;[exact Done|].
    exact (wc_volume_finished_covers _ _ _ _ _ _ _ _ _ G OC Run Done).
Qed.

Theorem wcm_complete_run native s g n images grid w x bias scale :
  wgmma_tf32_native_responds native -> tc_words_valid x -> tc_words_valid w ->
  wc_linear g=true -> 0<grid -> 0<tg_out_channels s -> 1<=n -> let plan:=wc_plan s grid 0 in exists acts final,
  wcm_fold_run native s g n images plan grid w x bias scale acts wc_initial final /\
  wc_schedule_exhausted (wc_tiles s g (images*tg_out_channels s)) grid final /\
  forall i,i<images*(n*tg_out_plane s) -> exists word,In (i,word) (wc_log final).
Proof.
  intros Responds X W Linear G OC N plan;set (rows:=images*tg_out_channels s).
  destruct (wc_schedule_from_tiles grid (wc_tiles s g rows) (wcf_staged s g rows plan w x)
    (wcf_unit_values native s g rows plan) (wcm_tile_stores (tg_out_channels s) n (tg_out_plane s) images bias scale) G)
    as [acts [final [Run Done]]].
  - intros t h T H. destruct (wc_raw_tile_ready native s grid w t h (wc_unit_a s g rows x t h) Responds
        (wc_unit_a_valid _ _ _ _ _ _ X) W) as [a [b [v [Images All]]]].
    exists a,b,v;split;[exact Images|];intros m c M C _ _;apply All;assumption.
  - exists acts,final;split;[exact Run|];split;[exact Done|].
    exact (wcm_finished_covers native s g n images plan grid w x bias scale acts final Linear OC G N Run Done).
Qed.

Lemma wc_planar_run_empty native free s g plan grid w x acts final :
  0<tg_out_channels s -> wcx_run native free s g 0 plan grid w x acts final ->
  final=wc_initial /\ acts=[].
Proof.
  intros OC Run;destruct (wc_zero_tiles s g OC) as [T _]. destruct free.
  - unfold wcx_run,wcf_run,wcf_step in Run;rewrite T in Run;eapply wc_run_empty_tiles;exact Run.
  - apply wc_guarded_run_as_publications in Run;rewrite T in Run;eapply wc_run_empty_tiles;exact Run.
Qed.

Lemma wc_volume_run_empty native s plan grid w x acts final :
  0<tg_out_channels s -> wcv_run native s 0 plan grid w x acts wc_initial final ->
  final=wc_initial /\ acts=[].
Proof.
  intros OC Run;unfold wcv_run,wcv_step,wcv_tiles in Run;rewrite wc_zero_batches in Run by exact OC.
  eapply wc_run_empty_tiles;exact Run.
Qed.

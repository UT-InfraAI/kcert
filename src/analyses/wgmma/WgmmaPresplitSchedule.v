(** Exhaust the two consumers of each persistent block.  The scheduling
    lemmas are independent of how a single tile obtains its values.  In
    particular the fallback instance below works for any native relation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.machine Require Import WgmmaTf32Contraction WgmmaWideContraction
  WgmmaSplitTf32Contraction WgmmaExpandedTf32Contraction WgmmaPresplitContraction.
From Kcert.Analyses.wgmma Require Import WgmmaPresplitPlan WgmmaFinishedCover.
Import ListNotations.
Open Scope nat_scope.

Section Schedule.
Variables native : Tf32Numerics.mma_tf32_dot -> Z -> Prop.
Variables (fast:bool) (s:wg_shape) (plan:wg_plan) (grid:nat).
Variables (xa:nat->nat->nat->Z) (xb:nat->nat->nat->nat->Z).
Local Notation run := (wpm_brun native fast s plan grid xa xb).

Lemma wp_brun_app a b start mid final :
  run a start mid -> run b mid final -> run (a++b) start final.
Proof.
  intros First Second;induction First;[exact Second|].
  simpl;econstructor;eauto.
Qed.

Local Definition exhausted u state :=
  ww_block_tiles s<=ww_block_tile grid u (wg_progress state u) \/
  wg_tiles s<=ww_unit_tile s grid u (wg_progress state u).

(** A tile with concrete staged images and register values supplies an
    actual [WpmStep].  Its progress counter is the only one that changes. *)
Local Definition tiles_ready :=
  forall tile,tile<wg_tiles s ->
    let bt:=xb (wg_tile_row s tile) in
    exists ia ib v, wg_staged (wsp_shape s) plan (wx_a s xa) (wx_b s bt) tile ia ib /\
      wpm_tile_values native fast s plan xa bt tile ia ib v.

Lemma wp_finish_unit u fuel : 0<grid -> tiles_ready -> u<ww_units grid -> forall start,
  ww_block_tiles s<=wg_progress start u+fuel ->
  exists acts final,run acts start final /\ exhausted u final /\
    forall other,other<>u -> wg_progress final other=wg_progress start other.
Proof.
  intros G Ready U. induction fuel as [|fuel IH];intros start Fuel.
  - exists [],start;split;[constructor|]. split;[left;unfold ww_block_tile;nia|auto].
  - destruct (Nat.ltb_spec (ww_block_tile grid u (wg_progress start u)) (ww_block_tiles s)) as [B|Done].
    2:{ exists [],start;split;[constructor|]. split;[left;lia|auto]. }
    set (tile:=ww_unit_tile s grid u (wg_progress start u)).
    destruct (Nat.ltb_spec tile (wg_tiles s)) as [Live|Done].
    2:{ exists [],start;split;[constructor|]. split;[right;exact Done|auto]. }
    destruct (Ready tile Live) as [ia [ib [v [Images Values]]]].
    set (mid:={|wg_progress:=wg_set_progress (wg_progress start) u (S (wg_progress start u));
               wg_log:=rev (wg_tile_outputs s tile v)++wg_log start|}).
    assert (M:wg_progress mid u=S (wg_progress start u)) by
      (unfold mid;cbn [wg_progress];unfold wg_set_progress;rewrite Nat.eqb_refl;reflexivity).
    destruct (IH mid ltac:(rewrite M;lia)) as [acts [final [Run [End Others]]]].
    exists (u::acts),final;split.
    + econstructor;[reflexivity| |exact Run]. eapply WpmStep;[exact U|exact B|exact Live|exact Images|exact Values].
    + split;[exact End|]. intros other Ne;rewrite Others by exact Ne;unfold mid;cbn [wg_progress].
      unfold wg_set_progress;rewrite (proj2 (Nat.eqb_neq _ _) Ne);reflexivity.
Qed.

Lemma wp_finish_units n : 0<grid -> tiles_ready -> n<=ww_units grid -> forall start,
  exists acts final,run acts start final /\ (forall u,u<n -> exhausted u final) /\
    forall u,n<=u -> wg_progress final u=wg_progress start u.
Proof.
  intros G Ready. induction n as [|n IH];intros N start.
  - exists [],start;split;[constructor|];split;[intros;lia|auto].
  - destruct (wp_finish_unit n (ww_block_tiles s) G Ready ltac:(lia) start ltac:(lia))
      as [a [mid [A [End Other]]]].
    destruct (IH ltac:(lia) mid) as [b [final [B [Before After]]]].
    exists (a++b),final;split;[eapply wp_brun_app;eassumption|];split.
    + intros u U. destruct (Nat.eq_dec u n) as [->|Ne];[|apply Before;lia].
      unfold exhausted in *;rewrite After by lia;exact End.
    + intros u U;rewrite After by lia;apply Other;lia.
Qed.

Theorem wp_schedule_from_tiles : 0<grid -> tiles_ready ->
  exists actions final,run actions wg_initial final /\ wp_schedule_exhausted s grid final.
Proof.
  intros G Ready. destruct (wp_finish_units (ww_units grid) G Ready ltac:(lia) wg_initial)
    as [acts [final [Run [Done _]]]]. exists acts,final;auto.
Qed.
End Schedule.

(** Constructive progress of a complete guarded-fallback dispatch. The
    result is the log of a reachable finished run even when native has no
    responses. This applies to both pre-split implementations. *)
Theorem wp_fallback_complete_run native gs rows kact base grid xa xb :
  0<grid -> wpl_base_validb base=true -> let s:=wpl_shape gs rows kact in
  exists acts final,
    wpm_brun native false s (wpl_plan s grid base) grid xa xb acts wg_initial final /\
    wp_schedule_exhausted s grid final /\ forall r c,r<rows -> c<wg_cols s ->
      exists word,In (wg_output_index s r c,word) (wg_log final).
Proof.
  intros G Base s. destruct (wp_schedule_from_tiles native false s (wpl_plan s grid base) grid xa xb G)
    as [acts [final [Run Done]]].
  - intros tile Live bt. destruct (wpl_staging_exists gs rows kact grid base xa bt tile Base) as [ia [ib Images]].
    exists ia,ib,(fun t i=>wx_source_value s xa bt (wg_tile_row s tile+wg_d_row t i) (wg_tile_col s tile+wg_d_col t i)).
    split;[exact Images|]. intros t i T I R C;reflexivity.
  - exists acts,final;split;[exact Run|];split;[exact Done|].
    exact (wp_presplit_finished_covers native false gs rows kact base grid xa xb acts final G Run Done).
Qed.

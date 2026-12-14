(** Couple the channel-min store to the original guard-free run.
    Each step uses the same scheduler, staged operands and accumulator
    function. Only the output list of the step changes. *)
From Stdlib Require Import Bool.Bool Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction WgmmaTf32Contraction
  WgmmaConvContraction WgmmaConvVolume WgmmaConvUnguarded.
From Kcert.Spec.target Require Import MmaNumerics Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.numerics Require Import PolicyOperations.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput.
From Kcert.Analyses.numerics Require Import WgmmaFoldTrace WgmmaFoldOrders WgmmaFoldQuad
  WgmmaFoldPublication WgmmaConvPremised WgmmaConvNumerics WgmmaPhaseConv.
Import ListNotations.
Open Scope nat_scope.

(** The fold of a channel group. Two operations (#1093):
    - [WcmOpMin scale]: the channel minimum of L2 #32 and #25, the lane [(v + bias) * scale] and the +inf-seeded
      first-NaN, first-tie minimum [wfold_min];
    - [WcmOpExpSum hw shift]: the channel sum of exponentials of a softmax with a constant shift (L2 #91), the lane
      [exp_hw((v + bias) - shift)] ([fp32-exp-hw/v1] with the hardware model [hw]: [mul.rn] by log2 e, then the
      model's [ex2.approx]) and the +0-seeded FP32 sum in increasing channel order. *)
Inductive wcm_op := WcmOpMin (scale:Z) | WcmOpExpSum (hw:fp32_hardware_functions) (shift:Z).
(** [fp32-exp-hw/v1]'s word: the source evaluator's result for a valid operand (for which it always exists). *)
Definition wcm_exp_word hw x := match fp32_exp_hw_compute hw x with Some r=>r | None=>0%Z end.
Definition wcm_lane_word bias (scale:wcm_op) (v:nat->Z) k :=
  match scale with
  | WcmOpMin factor=>policy_multiply (policy_add (v k) (bias k)) factor
  | WcmOpExpSum hw shift=>wcm_exp_word hw (policy_subtract (policy_add (v k) (bias k)) shift)
  end.
Definition wcm_op_step (scale:wcm_op) acc w :=
  match scale with WcmOpMin _=>wfold_min acc w | WcmOpExpSum _ _=>policy_add acc w end.
Definition wcm_op_seed (scale:wcm_op) : Z := match scale with WcmOpMin _=>wfold_pos_inf | WcmOpExpSum _ _=>0%Z end.
Definition wcm_min_word channels bias scale v :=
  wfold_indexed (fun k acc=>wcm_op_step scale acc (wcm_lane_word bias scale v k)) (wcm_op_seed scale) channels.
(** The in-register combine of a group's lanes: the quad butterflies of the minimum
    ([WgmmaFoldQuad.wfold_quad_group_min]), or the quad chain of the sum ([WgmmaFoldQuad.wfold_quad_chain] over the
    group's [16/n] blocks of 8 local channels). *)
Definition wcm_channelsb oc n := Nat.eqb oc 128 || (Nat.eqb oc 64 && Nat.eqb n 1).

Lemma wcm_channelsb_sound oc n : wcm_channelsb oc n=true -> oc=128 \/ (oc=64 /\ n=1).
Proof.
  unfold wcm_channelsb;rewrite orb_true_iff,andb_true_iff,!Nat.eqb_eq;tauto.
Qed.

Definition wcm_tile_word oc n a (scale:wcm_op) (lane:nat->Z) :=
  match scale with
  | WcmOpMin _=>wfold_quad_group_min (if Nat.eqb oc 64 then 2 else n) a lane
  | WcmOpExpSum _ _=>wfold_quad_chain (oc/8/n) (wcm_op_step scale) (wcm_op_seed scale) lane
  end.
(** Both combines are the group's source-order fold, bit for bit. *)
Lemma wcm_tile_word_source oc n a scale lane : wcm_channelsb oc n=true -> (n=1 \/ n=2) -> a<n ->
  wcm_tile_word oc n a scale lane =
  wfold_indexed (fun k acc=>wcm_op_step scale acc (lane k)) (wcm_op_seed scale) (oc/n).
Proof.
  intros Channels N A. apply wcm_channelsb_sound in Channels as [->|[-> ->]].
  - destruct scale as [factor|hw shift];cbn [wcm_tile_word wcm_op_step wcm_op_seed].
    + apply wfold_quad_group_min_source;assumption.
    + rewrite wfold_quad_chain_source. destruct N as [-> | ->];reflexivity.
  - destruct scale as [factor|hw shift];cbn [wcm_tile_word wcm_op_step wcm_op_seed].
    + apply (wfold_quad_group_min_source 2 a);lia.
    + rewrite wfold_quad_chain_source. reflexivity.
Qed.

(** The fold kernel's stores of a tile half with [n] channel groups ([n = 1]: L2 #32 and #91, one fold of the 128
    channels per pixel; [n = 2]: the pair route of L2 #25, one fold per parity half). Conv pixel [i] (row [i] of the
    tile's pixels) publishes the [n] words [n*i + a], [a < n], each the in-register combine of group [a]
    ([wcm_tile_word]) of the lanes [wcm_lane_word] of [value (a*(OC/n) + k)] and [bias[k]]. *)
Definition wcm_tile_stores oc n plane images bias scale tile half (value:nat->nat->Z) :=
  flat_map (fun row=>let i:=128*tile+64*half+row in
    if i <? images*plane then
      map (fun a=>(n*i+a,wcm_tile_word oc n a scale (wcm_lane_word bias scale (fun k=>value row (a*(oc/n)+k)))))
        (seq 0 n)
    else [])
    (seq 0 64).

Definition wcm_fold_run native s g n images plan grid w x bias scale :=
  let rows:=images*tg_out_channels s in
  wcv_run_with (wcv_step_with (wc_tiles s g rows) grid (wcf_staged s g rows plan w x)
    (wcf_unit_values native s g rows plan) (wcm_tile_stores (tg_out_channels s) n (tg_out_plane s) images bias scale)).

(** Output word [i] of [n] groups: conv pixel [i/n] (image [(i/n)/plane], position [(i/n) mod plane]), group
    [i mod n], whose channel [k < oc/n] is the conv channel [(i mod n)*(oc/n) + k] with the bias word [k]. *)
Definition wcm_store_words s n images bias scale (raw:list wfold_event) i out :=
  let plane:=tg_out_plane s in let oc:=tg_out_channels s in let size:=oc/n in
  i<images*(n*plane) /\ exists v:nat->Z,
    out=wcm_min_word size bias scale v /\
    forall k,k<size -> In (wfold_channel_site oc plane ((i/n)/plane) ((i/n) mod plane) ((i mod n)*size+k),v k) raw.

Lemma wcm_tile_store_words s g n images bias scale tile half value :
  tg_shape_validb s=true -> tg_out_d s=1 -> wc_linear g=true -> wcm_channelsb (tg_out_channels s) n=true ->
  0<tg_out_plane s -> half<2 -> (n=1 \/ n=2) ->
  forall i out, In (i,out) (wcm_tile_stores (tg_out_channels s) n (tg_out_plane s) images bias scale tile half value) ->
  wcm_store_words s n images bias scale (wc_unit_outputs s g (images*tg_out_channels s) tile half value) i out.
Proof.
  intros Valid Depth Linear Channels Plane Half N i out Store. apply in_flat_map in Store as [m [M Slot]].
  apply in_seq in M. set (i':=128*tile+64*half+m) in *.
  set (oc:=tg_out_channels s) in *.
  change (In (i,out) (if i' <? images*tg_out_plane s then
    map (fun a=>(n*i'+a,wcm_tile_word oc n a scale (wcm_lane_word bias scale (fun k=>value m (a*(oc/n)+k)))))
      (seq 0 n) else [])) in Slot.
  destruct (i' <? images*tg_out_plane s) eqn:Live; [|contradiction].
  apply Nat.ltb_lt in Live. apply in_map_iff in Slot as [a [Eq A]]. apply in_seq in A.
  injection Eq as <- <-. assert (Pos:0<n) by lia.
  assert (Div:(n*i'+a)/n=i') by (symmetry; apply Nat.div_unique with (r:=a); lia).
  assert (Mod:(n*i'+a) mod n=a) by (symmetry; apply Nat.mod_unique with (q:=i'); lia).
  split; [nia|]. rewrite Div,Mod. exists (fun k=>value m (a*(oc/n)+k)). split.
  - rewrite wcm_tile_word_source by (assumption || lia). reflexivity.
  - intros k K. set (p:=tg_out_plane s) in *. set (b:=i'/p).
    change (k<oc/n) in K.
    assert (Size:a*(oc/n)+k<oc) by
      (apply wcm_channelsb_sound in Channels as [->|[-> ->]];
       [destruct N as [-> | ->];cbn in K |- *;lia|cbn in K |- *;lia]).
    assert (B:b<images) by (unfold b; apply Nat.Div0.div_lt_upper_bound; lia).
    assert (Rem:i' mod p<p) by (apply Nat.mod_upper_bound; lia).
    pose proof (wfold_tile_operand s g (images*tg_out_channels s) b (i' mod p) (a*(oc/n)+k) value Valid Depth Linear
      Rem Size ltac:(fold oc;nia)) as Site.
    cbv zeta in Site. fold p oc in Site.
    replace (b*p+i' mod p) with i' in Site by (unfold b; pose proof (Nat.div_mod_eq i' p); lia).
    assert (Tile:tile=i'/128) by (apply Nat.div_unique with (r:=64*half+m); unfold i'; lia).
    assert (Slot:64*half+m=i' mod 128) by (apply Nat.mod_unique with (q:=tile); unfold i'; lia).
    rewrite <-Tile,<-Slot in Site.
    replace ((64*half+m)/64) with half in Site by (apply Nat.div_unique with (r:=m); lia).
    replace ((64*half+m) mod 64) with m in Site by (apply Nat.mod_unique with (q:=half); lia).
    exact Site.
Qed.

Definition wcm_covered s n images bias scale raw log :=
  forall i v, In (i,v) log -> wcm_store_words s n images bias scale raw i v.

Local Lemma cover_append s n images bias scale raw prev add more :
  wcm_covered s n images bias scale raw prev -> wcm_covered s n images bias scale add more ->
  wcm_covered s n images bias scale (rev add++raw) (rev more++prev).
Proof.
  intros Old New i v Member. apply in_app_or in Member as [M|M].
  - apply (proj2 (in_rev _ _)) in M. destruct (New i v M) as [B [f [E Sites]]].
    split; [exact B|]. exists f. split; [exact E|]. intros. apply in_or_app; left; apply (proj1 (in_rev _ _)), Sites; assumption.
  - destruct (Old i v M) as [B [f [E Sites]]]. split; [exact B|]. exists f. split; [exact E|].
    intros. apply in_or_app; right; apply Sites; assumption.
Qed.

Theorem wcm_fold_run_raw native s g n images plan grid w x bias scale :
  tg_shape_validb s=true -> tg_out_d s=1 -> wc_linear g=true -> wcm_channelsb (tg_out_channels s) n=true -> 0<tg_out_plane s ->
  (n=1 \/ n=2) ->
  forall actions start finish,wcm_fold_run native s g n images plan grid w x bias scale actions start finish ->
  forall raw,wc_progress raw=wc_progress start -> wcm_covered s n images bias scale (wc_log raw) (wc_log start) ->
  exists final,wcf_run native s g (images*tg_out_channels s) plan grid w x actions raw final /\
    wcm_covered s n images bias scale (wc_log final) (wc_log finish).
Proof.
  intros Valid Depth Linear OC Plane N actions start finish Run. induction Run as [state|a acts state mid last Step Tail IH].
  - intros raw Same Cover. exists raw; split; [constructor|assumption].
  - intros raw Same Cover. destruct Step as [unit state ia ib value U t half T Staged Values].
    set (rows:=images*tg_out_channels s) in *.
    set (next:= {|wc_progress:=wc_set_progress (wc_progress state) unit (S (wc_progress state unit));
      wc_log:=rev (wc_unit_outputs s g rows t half value)++wc_log raw|}).
    assert (Next: wcf_step native s g rows plan grid w x unit raw next).
    { unfold next,t,half. rewrite <-Same. econstructor; cbv zeta; rewrite ?Same; eassumption. }
    destruct (IH next eq_refl) as [final [Runs Words]].
    { apply cover_append; [exact Cover|]. intros i v.
      apply wcm_tile_store_words; try assumption. apply Nat.mod_upper_bound; lia. }
    exists final; split; [econstructor; eassumption|exact Words].
Qed.

Theorem wcm_machine_words_at : forall params, tc_profile_admissible params ->
  forall native s g n images plan grid w x bias scale actions final,
  wgmma_tf32_numerical_conformance params native -> tg_shape_validb s=true ->
  tg_out_d s=1 -> wc_linear g=true -> wcm_channelsb (tg_out_channels s) n=true -> 0<tg_out_plane s -> (n=1 \/ n=2) ->
  tc_words_valid w -> tc_words_valid x -> wcf_precondition true s (images*tg_out_channels s) w x ->
  wcm_fold_run native s g n images plan grid w x bias scale actions wc_initial final ->
  exists raw, wcf_run native s g (images*tg_out_channels s) plan grid w x actions wc_initial raw /\
  forall i out, In (i,out) (wc_log final) ->
    wcm_store_words s n images bias scale (wc_log raw) i out /\
    forall j word, In (j,word) (wc_log raw) -> wc_published_related params s w x (images*tg_out_channels s) j word.
Proof.
  intros params Profile native s g n images plan grid w x bias scale actions final Device Shape D Linear OC Plane
    N W X Pre Run.
  destruct (wcm_fold_run_raw native s g n images plan grid w x bias scale Shape D Linear OC Plane N
    actions wc_initial final Run wc_initial eq_refl ltac:(intros i v H; inversion H)) as [raw [Runs Cover]].
  exists raw; split; [exact Runs|]. intros i out Member. split; [apply Cover,Member|].
  apply (wc_initial_run_outputs_related_at params Profile native s g (images*tg_out_channels s) plan grid w x
    actions raw Shape W X Device).
  exact (wcx_run_guarded_below native true s g _ plan grid w x actions raw W X Pre Runs).
Qed.

(** Construct the one-fragment certificate of the actual store. The
    dense witness is only queried at this owner's channel sites. *)
Definition wcm_dense oc plane (v:nat->Z) i := v ((i/plane) mod oc).
Lemma wcm_dense_channel oc plane b p v k : p<plane -> k<oc ->
  wcm_dense oc plane v (wfold_channel_site oc plane b p k)=v k.
Proof.
  intros P K. unfold wcm_dense,wfold_channel_site.
  rewrite (proj1 (wpc_divmod _ _ _ P)),(proj2 (wpc_divmod b oc k K)); reflexivity.
Qed.

Theorem wcm_store_certificate s images bias scale raw i out :
  0<tg_out_plane s -> wcm_store_words s 1 images bias (WcmOpMin scale) raw i out ->
  let oc:=tg_out_channels s in let plane:=tg_out_plane s in let b:=i/plane in let p:=i mod plane in
  exists y chunks carries, wfold_channel_check oc plane b p bias scale y chunks carries out=true /\
    incl (concat chunks) raw.
Proof.
  intros Plane [_ [v [Eq Sites]]] oc plane b p.
  rewrite Nat.div_1_r in Eq.
  assert (Sites1:forall k,k<oc -> In (wfold_channel_site oc plane b p k,v k) raw).
  { intros k K. pose proof (Sites k ltac:(rewrite Nat.div_1_r; exact K)) as H.
    rewrite !Nat.div_1_r,Nat.mod_1_r in H. exact H. }
  clear Sites. rename Sites1 into Sites. fold oc in Eq.
  set (y:=wcm_dense oc plane v). set (site:=wfold_channel_site oc plane b p).
  set (events:=wfold_stream (wfold_order site oc) y).
  exists y,[events],[out]. split.
  - unfold wfold_channel_check; fold site. apply wfold_check_spec. cbn [concat wfold_trace]. rewrite app_nil_r.
    assert (Exact:out=fold_left (wfold_word_step wfold_min
      (fun i v=>policy_multiply (policy_add v (bias ((i/plane) mod oc))) scale)) events wfold_pos_inf).
    { unfold events. rewrite wfold_indexed_source. rewrite Eq. unfold wcm_min_word. cbn [wcm_op_step wcm_op_seed]. fold oc.
      assert (P:p<plane) by (apply Nat.mod_upper_bound; lia).
      assert (Ext:forall n, n<=oc ->
        wfold_indexed (fun k acc=>wfold_min acc (wcm_lane_word bias (WcmOpMin scale) v k)) wfold_pos_inf n =
        wfold_indexed (fun k acc=>wfold_min acc (policy_multiply
          (policy_add (y (site k)) (bias ((site k/plane) mod oc))) scale)) wfold_pos_inf n).
      { induction n as [|k IH]; intros K; [reflexivity|]. cbn [wfold_indexed].
        rewrite <-IH by lia. unfold y,site,wcm_lane_word. rewrite wcm_dense_channel by lia.
        unfold wfold_channel_site. rewrite (proj1 (wpc_divmod _ _ _ P)),(proj2 (wpc_divmod b oc k ltac:(lia))).
        reflexivity. }
      apply Ext; lia. }
    fold events. rewrite <-Exact. auto.
  - cbn [concat]. rewrite app_nil_r. intros pair E. apply in_map_iff in E as [j [<- J]].
    apply in_map_iff in J as [k [<- K]]. apply in_seq in K. unfold y,site.
    assert (P:p<plane) by (apply Nat.mod_upper_bound; lia).
    rewrite ?wcm_dense_channel by lia. apply Sites; lia.
Qed.

Corollary wcm_store_documented native s g images plan grid w x actions raw i out bias scale :
  h100_wgmma_tf32_documented_conformance native -> tg_shape_validb s=true ->
  tc_words_valid w -> tc_words_valid x -> wcf_precondition true s (images*tg_out_channels s) w x ->
  wcf_run native s g (images*tg_out_channels s) plan grid w x actions wc_initial raw ->
  0<tg_out_plane s -> wcm_store_words s 1 images bias (WcmOpMin scale) (wc_log raw) i out ->
  let oc:=tg_out_channels s in let plane:=tg_out_plane s in let b:=i/plane in let p:=i mod plane in
  exists y chunks carries, wfold_channel_check oc plane b p bias scale y chunks carries out=true /\
    incl (concat chunks) (wc_log raw) /\
    forall k,k<oc -> wc_published_related wgmma_tf32_documented_parameters s w x (images*oc)
      (wfold_channel_site oc plane b p k) (y (wfold_channel_site oc plane b p k)).
Proof.
  intros Device Shape W X Pre Run Plane Store oc plane b p.
  destruct (wcm_store_certificate _ _ _ _ _ _ _ Plane Store) as [y [chunks [carries [Check Covered]]]].
  exists y,chunks,carries;split;[exact Check|split;[exact Covered|]].
  destruct (wfold_guard_free_compose _ _ _ _ _ _ _ _ _ _ Device Shape W X Pre Run
    _ _ _ _ [] _ _ _ _ _ Check ltac:(intros z H;inversion H) Covered) as [_ Words].
  intros k K. apply Words. cbn [app]. apply in_map, in_seq. lia.
Qed.

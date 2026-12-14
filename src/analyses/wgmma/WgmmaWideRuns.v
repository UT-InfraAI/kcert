(** Finished runs of the wide single-TF32 [wgmma] machine (spec/machine/WgmmaWideContraction.v, [ww_run]).

    [WgmmaResponseRuns.wp_complete_run] constructs a finished run of the pre-split machine from the explicit scalar
    response hypothesis [wgmma_tf32_native_responds]. This file does the same for the wide single-TF32 machine, whose
    tile order (two consumer warpgroups per block, [ww_unit_tile]) is the one the pre-split machine uses, so the
    publication-history and exhaustion statements of WgmmaFinishedCover.v apply unchanged. The new facts are the
    response of one single-TF32 tile ([wg_responsive_tile]: a guarded tile either runs the native chain, which
    responds, or publishes the source word), the scheduling of every unit ([ww_schedule_from_tiles]) and the cover of
    every active output by the log of a finished run ([ww_finished_run_covers]). No axiom and no new hypothesis. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import OrderedTileGemm WgmmaTf32Contraction WgmmaWideContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.wgmma Require Import WgmmaGemmPlan WgmmaLayout WgmmaTileCover WgmmaFinishedCover WgmmaResponseRuns
  WgmmaWidePlan.
Import ListNotations.
Open Scope nat_scope.

(** ** One tile responds *)
Theorem wg_responsive_tile native s plan a b tile ia ib :
  wgmma_tf32_native_responds native -> wg_tile_n_validb (wg_tile_n s)=true ->
  (forall i,floating_raw_valid Binary32 (a i)) -> (forall i,floating_raw_valid Binary32 (b i)) ->
  wg_staged s plan a b tile ia ib ->
  exists value,wg_tile_values native s plan a b tile ia ib value.
Proof.
  intros Responds Width A B Images. unfold wg_tile_values.
  destruct (wg_guardb s a b tile).
  2:{ exists (fun t i=>wg_source_value s a b (wg_tile_row s tile+wg_d_row t i) (wg_tile_col s tile+wg_d_col t i));auto. }
  assert (All:forall t i,t<128 -> i<wg_d_registers (wg_tile_n s) -> exists word,
    wg_native_chain native plan tile ia ib (wg_d_row t i) (wg_d_col t i) (seq 0 (wg_steps s)) 0%Z word).
  { intros t i T I. destruct (wg_d_fragment_in_tile _ Width _ _ T I) as [M N].
    assert (Raw:forall st,In st (seq 0 (wg_steps s)) ->
      wg_step_words_valid plan tile ia ib (wg_d_row t i) (wg_d_col t i) st).
    { intros st InSt. apply in_seq in InSt.
      eapply wg_staged_step_valid;[exact A|exact B|exact Images|exact M|exact N|lia]. }
    destruct (wg_chain_responds _ _ _ _ _ _ _ _ Responds Raw 0%Z ltac:(change (0<=0<4294967296)%Z;lia)) as [word [Chain _]].
    exists word;exact Chain. }
  destruct (wg_finite_table (fun t i word=>wg_native_chain native plan tile ia ib (wg_d_row t i) (wg_d_col t i)
    (seq 0 (wg_steps s)) 0%Z word) 128 (wg_d_registers (wg_tile_n s)) All) as [v OK].
  exists v;intros t i T I R C;apply OK;assumption.
Qed.

(** ** Scheduling and cover of the wide machine *)
Section Schedule.
Variables native : Tf32Numerics.mma_tf32_dot -> Z -> Prop.
Variables (s:wg_shape) (plan:wg_plan) (grid:nat) (a b:nat->Z).
Local Notation run := (ww_run native s plan grid a b).

Lemma ww_run_app x y start mid final :
  run x start mid -> run y mid final -> run (x++y) start final.
Proof.
  intros First Second;induction First;[exact Second|].
  simpl;econstructor;eauto.
Qed.

Lemma ww_step_keeps_publications act old next :
  ww_step native s plan grid a b act old next ->
  wp_publication_history s grid old -> wp_publication_history s grid next.
Proof.
  intros Step H. destruct Step as [unit st ia ib value Unit tile Block Valid Staged Values].
  intros u k t i K T I. cbv zeta. intros R C.
  change (k<wg_set_progress (wg_progress st) unit (S (wg_progress st unit)) u) in K.
  unfold wg_set_progress in K. destruct (Nat.eqb_spec u unit) as [->|Ne].
  - destruct (Nat.eq_dec k (wg_progress st unit)) as [->|Earlier].
    + exists (value t i). apply in_or_app;left;apply (proj1 (in_rev _ _)).
      apply wp_tile_publishes;auto.
    + destruct (H unit k t i ltac:(lia) T I R C) as [v InOld].
      exists v;apply in_or_app;right;exact InOld.
  - destruct (H u k t i K T I R C) as [v InOld].
    exists v;apply in_or_app;right;exact InOld.
Qed.

Theorem ww_run_keeps_publications actions start finish :
  run actions start finish ->
  wp_publication_history s grid start -> wp_publication_history s grid finish.
Proof.
  intros Run. induction Run as [state|unit acts state mid last Step Tail IH];[auto|].
  intros H;apply IH. eapply ww_step_keeps_publications;eassumption.
Qed.

(** A run that exhausted the schedule published every active output. *)
Theorem ww_finished_run_covers actions final :
  0<grid -> wg_tile_n_validb (wg_tile_n s)=true ->
  run actions wg_initial final ->
  wp_schedule_exhausted s grid final ->
  forall row col,row<wg_rows s -> col<wg_cols s ->
    exists word,In (wg_output_index s row col,word) (wg_log final).
Proof.
  intros G N Run Done row col R C.
  destruct (wp_output_tile_owner _ _ _ _ G N R C) as [u [k [t [i [U [B [Tile [T [I [Y X]]]]]]]]]].
  assert (Cols:0<wg_col_tiles s) by (unfold wg_tiles in Tile;nia).
  assert (K:k<wg_progress final u).
  { destruct (Compare_dec.le_dec (wg_progress final u) k) as [Le|];[|lia].
    destruct (Done u U) as [End|End].
    - unfold ww_block_tile in B,End;nia.
    - pose proof (wp_unit_tile_monotone s grid u _ _ Cols Le);lia. }
  assert (Hist:wp_publication_history s grid final).
  { eapply ww_run_keeps_publications;[exact Run|]. intros u' k' t' i' Bad; inversion Bad. }
  specialize (Hist u k t i K T I);cbv zeta in Hist;rewrite Y,X in Hist;auto.
Qed.

Local Definition exhausted u state :=
  ww_block_tiles s<=ww_block_tile grid u (wg_progress state u) \/
  wg_tiles s<=ww_unit_tile s grid u (wg_progress state u).

Local Definition tiles_ready :=
  forall tile,tile<wg_tiles s ->
    exists ia ib v,wg_staged s plan a b tile ia ib /\ wg_tile_values native s plan a b tile ia ib v.

Lemma ww_finish_unit u fuel : 0<grid -> tiles_ready -> u<ww_units grid -> forall start,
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
    + exact (WwRunStep native s plan grid a b u acts start mid final
        (WwStep native s plan grid a b u start ia ib v U B Live Images Values) Run).
    + split;[exact End|]. intros other Ne;rewrite Others by exact Ne;unfold mid;cbn [wg_progress].
      unfold wg_set_progress;rewrite (proj2 (Nat.eqb_neq _ _) Ne);reflexivity.
Qed.

Lemma ww_finish_units n : 0<grid -> tiles_ready -> n<=ww_units grid -> forall start,
  exists acts final,run acts start final /\ (forall u,u<n -> exhausted u final) /\
    forall u,n<=u -> wg_progress final u=wg_progress start u.
Proof.
  intros G Ready. induction n as [|n IH];intros N start.
  - exists [],start;split;[constructor|];split;[intros;lia|auto].
  - destruct (ww_finish_unit n (ww_block_tiles s) G Ready ltac:(lia) start ltac:(lia))
      as [x [mid [X [End Other]]]].
    destruct (IH ltac:(lia) mid) as [y [final [Y [Before After]]]].
    exists (x++y),final;split;[eapply ww_run_app;eassumption|];split.
    + intros u U. destruct (Nat.eq_dec u n) as [->|Ne];[|apply Before;lia].
      unfold exhausted in *;rewrite After by lia;exact End.
    + intros u U;rewrite After by lia;apply Other;lia.
Qed.

Theorem ww_schedule_from_tiles : 0<grid -> tiles_ready ->
  exists actions final,run actions wg_initial final /\ wp_schedule_exhausted s grid final.
Proof.
  intros G Ready. destruct (ww_finish_units (ww_units grid) G Ready ltac:(lia) wg_initial)
    as [acts [final [Run [Done _]]]]. exists acts,final;auto.
Qed.
End Schedule.

(** ** A complete run of a caller *)
Lemma ww_run_empty_rows native narrow gs kact plan grid a b acts state :
  ww_run native (ww_shape (ww_single_kind narrow) gs 0 kact) plan grid a b acts wg_initial state ->
  state=wg_initial /\ acts=[].
Proof.
  intros Run;inversion Run;subst;[auto|].
  match goal with H:ww_step _ _ _ _ _ _ _ _ _ |- _=>inversion H;subst end.
  match goal with H:?tile<wg_tiles _ |- _ => change (tile<0) in H;lia end.
Qed.

Theorem ww_complete_run native narrow gs rows kact base grid A B :
  wgmma_tf32_native_responds native -> 0<grid -> ww_base_validb (ww_single_kind narrow) base=true ->
  tc_words_valid A -> tc_words_valid B ->
  let s:=ww_shape (ww_single_kind narrow) gs rows kact in
  exists acts final,
    ww_run native s (ww_plan (ww_single_kind narrow) s grid base) grid (wgg_a gs A kact) (wgg_b gs B kact) acts wg_initial final /\
    wp_schedule_exhausted s grid final /\ forall r c,r<rows -> c<gt_columns gs ->
      exists word,In (r*gt_columns gs+c,word) (wg_log final).
Proof.
  intros Responds G Base Av Bv s.
  assert (Width:wg_tile_n_validb (wg_tile_n s)=true) by exact (ww_tile_n_valid (ww_single_kind narrow)).
  destruct (ww_schedule_from_tiles native s (ww_plan (ww_single_kind narrow) s grid base) grid (wgg_a gs A kact) (wgg_b gs B kact) G)
    as [acts [final [Run Done]]].
  - intros tile Live.
    destruct (ww_staging_exists narrow gs rows kact grid base (wgg_a gs A kact) (wgg_b gs B kact) tile Base) as [ia [ib Images]].
    destruct (wg_responsive_tile native s (ww_plan (ww_single_kind narrow) s grid base) (wgg_a gs A kact) (wgg_b gs B kact) tile ia ib
      Responds Width (wgg_a_valid gs A kact Av) (wgg_b_valid gs B kact Bv) Images) as [value Values].
    exists ia,ib,value;split;assumption.
  - exists acts,final;split;[exact Run|];split;[exact Done|].
    intros r c R C.
    exact (ww_finished_run_covers native s _ grid _ _ acts final G Width Run Done r c R C).
Qed.

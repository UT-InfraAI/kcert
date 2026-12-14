(** The machine's prefix relation permits [].  Record the indices of each
    completed counter value in the *actual* log, then specialize this
    invariant to an exhausted persistent grid. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.machine Require Import WgmmaTf32Contraction WgmmaWideContraction
  WgmmaPresplitContraction WgmmaSplitTf32Contraction WgmmaExpandedTf32Contraction.
From Kcert.Analyses.wgmma Require Import WgmmaTileCover WgmmaSplitOutput WgmmaPresplitPlan WgmmaGemmPlan.
Import ListNotations.
Open Scope nat_scope.

Definition wp_publication_history s grid state :=
  forall u k t i, k<wg_progress state u -> t<128 -> i<wg_d_registers (wg_tile_n s) ->
    let tile:=ww_unit_tile s grid u k in
    let row:=wg_tile_row s tile+wg_d_row t i in let col:=wg_tile_col s tile+wg_d_col t i in
    row<wg_rows s -> col<wg_cols s -> exists raw, In (wg_output_index s row col,raw) (wg_log state).

Lemma wp_step_keeps_publications native fast s plan grid xa xb act old next :
  wpm_step native fast s plan grid xa xb act old next ->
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

Theorem wp_brun_keeps_publications native fast s plan grid xa xb actions start finish :
  wpm_brun native fast s plan grid xa xb actions start finish ->
  wp_publication_history s grid start -> wp_publication_history s grid finish.
Proof.
  intros Run. induction Run as [state|unit xbt acts state mid last Bt Step Tail IH];[auto|].
  intros H;apply IH. eapply wp_step_keeps_publications;eassumption.
Qed.

Definition wp_schedule_exhausted s grid state := forall u, u<ww_units grid ->
  ww_block_tiles s<=ww_block_tile grid u (wg_progress state u) \/
  wg_tiles s<=ww_unit_tile s grid u (wg_progress state u).

Lemma wp_unit_tile_monotone s grid u a b :
  0<wg_col_tiles s -> a<=b -> ww_unit_tile s grid u a<=ww_unit_tile s grid u b.
Proof.
  intros C LE. set (cols:=wg_col_tiles s) in *.
  assert (Digit:forall x,(2*(x/cols)+u mod 2)*cols+x mod cols=x+(x/cols+u mod 2)*cols).
  { intros x;pose proof (Nat.div_mod x cols ltac:(lia));nia. }
  unfold ww_unit_tile;fold cols;rewrite !Digit.
  assert (B:ww_block_tile grid u a<=ww_block_tile grid u b) by (unfold ww_block_tile;nia).
  pose proof (Nat.div_le_mono _ _ cols ltac:(lia) B);nia.
Qed.

(** Terminal membership is a fact about one actual machine log for every
    active coordinate.  A run ending before a live tile fails the exhaustion
    hypothesis.  The same machine underlies wp, wpi and wpe. *)
Theorem wp_finished_brun_covers native fast s plan grid xa xb actions final :
  0<grid -> wg_tile_n_validb (wg_tile_n s)=true ->
  wpm_brun native fast s plan grid xa xb actions wg_initial final ->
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
  { eapply wp_brun_keeps_publications;[exact Run|]. intros u' k' t' i' Bad; inversion Bad. }
  specialize (Hist u k t i K T I);cbv zeta in Hist;rewrite Y,X in Hist;auto.
Qed.

(** The plan pads K to a multiple of 32.  Each original term, for each of
    its three split products, occurs in a specific instruction and promotion
    group.  The group partition above also fixes their reduction order. *)
Theorem wpi_plan_slice_cover gs rows kact k part :
  k<kact -> part<3 -> let s:=wpl_shape gs rows kact in
  exists group st lane,group<wsp_groups s /\ In st (wsp_group_steps s group) /\ lane<8 /\
    wsp_part (8*st+lane)=part /\ wsp_term (8*st+lane)=k.
Proof.
  intros K Part s. set (st:=3*(k/8)+part).
  pose proof (Nat.div_mod k 8 ltac:(lia)) as Dig.
  pose proof (Nat.mod_upper_bound k 8 ltac:(lia)) as Lane.
  assert (Live:st<wg_steps (wsp_shape s)).
  { change (st<3*wgg_depth kact/8).
    destruct (wgg_depth_facts kact) as [Depth [Aligned _]].
    pose proof (Nat.div_mod (wgg_depth kact) 32 ltac:(lia)).
    apply Nat.div_le_lower_bound;unfold st;lia. }
  destruct (proj2 (wpi_step_group_iff _ _ _ Live) eq_refl) as [G S].
  exists (st/wsp_group),st,(k mod 8);split;[exact G|];split;[exact S|];split;[exact Lane|].
  replace (8*st+k mod 8) with (k/8*24+(part*8+k mod 8)) by (unfold st;lia).
  destruct (wsp_decompose (k/8) part (k mod 8) Part Lane) as [A B];split;[exact A|lia].
Qed.

(** The store reads the final promoted result of precisely those groups.
    On the fallback branch the same register publishes the source word. *)
Theorem wpi_owned_register_reduction native fast s plan xa xb tile a b value t i row col :
  wpm_tile_values native fast s plan xa xb tile a b value ->
  t<128 -> i<wg_d_registers (wg_tile_n s) ->
  wg_tile_row s tile+wg_d_row t i=row -> wg_tile_col s tile+wg_d_col t i=col ->
  row<wg_rows s -> col<wg_cols s ->
  In (wg_output_index s row col,value t i) (wg_tile_outputs s tile value) /\
  (if wpm_guardb fast s xa xb tile then
    exists partial, (forall g,g<wsp_groups s ->
      wg_native_chain native plan tile a b (wg_d_row t i) (wg_d_col t i) (wsp_group_steps s g) 0%Z (partial g))
      /\ value t i=wsp_promoted partial (wsp_groups s)
      /\ flat_map (wsp_group_steps s) (seq 0 (wsp_groups s))=seq 0 (wg_steps (wsp_shape s))
   else value t i=wx_source_value s xa xb row col).
Proof.
  intros Values T I Y X R C;split;[eapply wp_tile_publishes;eassumption|].
  specialize (Values t i T I ltac:(lia) ltac:(lia)).
  destruct (wpm_guardb fast s xa xb tile).
  - destruct Values as [p [Groups Reduce]]. exists p;auto using wpi_group_partition.
  - rewrite Y,X in Values;exact Values.
Qed.

Corollary wp_presplit_finished_covers native fast gs rows kact base grid xa xb actions final :
  0<grid -> let s:=wpl_shape gs rows kact in
  wpm_brun native fast s (wpl_plan s grid base) grid xa xb actions wg_initial final ->
  wp_schedule_exhausted s grid final -> forall r c,r<rows -> c<wg_cols s ->
    exists word,In (wg_output_index s r c,word) (wg_log final).
Proof.
  intros G s Run Done. exact (wp_finished_brun_covers native fast s (wpl_plan s grid base) grid xa xb actions final G eq_refl Run Done).
Qed.

Lemma wp_run_empty_rows native fast gs kact plan grid xa xb acts state :
  wpm_brun native fast (wpl_shape gs 0 kact) plan grid xa xb acts wg_initial state ->
  state=wg_initial /\ acts=[].
Proof.
  intros Run;inversion Run;subst;[auto|].
  match goal with H:wpm_step _ _ _ _ _ _ _ _ _ _ |- _=>inversion H;subst end.
  match goal with H:?tile<wg_tiles _ |- _ => change (tile<0) in H;lia end.
Qed.

(** Half-tile fragments of the per-(batch, channel) shifted moments (#988, moments part).

    The im2col consumers hold 64 consecutive linear pixels [b*plane + p] each. The restated moments order folds,
    for each row [b*oc + c] and each slot [j < slots], the positions of image [b] that lie in the global half-tile
    [b*plane/64 + j], in increasing order from [(+0, +0)], with one anchor per row; stats then folds the [slots]
    pairs in increasing [j] (the existing [norms.stats] fold, count [slots]). A slot past the image's last
    half-tile is an empty fragment, [(+0, +0)].

    - [wmf_cover]: the fragments of an image partition its plane in order;
    - [wmf_tile_partial_words]: a tile half's partial words fold words that the same tile half publishes;
    - [wmf_fold_run_raw], [wmf_machine_words_at]: the run-level relation of the fused store;
    - [wmf_stats_published]: stats' fold of the published slots is the restated two-level source fold of words
      published at every position of the plane. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction WgmmaTf32Contraction
  WgmmaConvContraction WgmmaConvVolume WgmmaConvUnguarded.
From Kcert.Spec.target Require Import MmaNumerics Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.numerics Require Import PolicyOperations.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput.
From Kcert.Analyses.numerics Require Import WgmmaFoldTrace WgmmaFoldOrders
  WgmmaFoldPublication WgmmaConvPremised WgmmaConvNumerics WgmmaPhaseConv.
Import ListNotations.
Open Scope nat_scope.

(** ** Geometry *)
(** The first and last global half-tiles of image [b]. *)
Definition wmf_first plane b := (b*plane)/64.
Definition wmf_last plane b := (S b*plane-1)/64.
(** Fragment [j] of image [b]: the local positions of half-tile [wmf_first plane b + j] inside the image. *)
Definition wmf_lo plane b j := Nat.max (64*(wmf_first plane b+j)) (b*plane)-b*plane.
Definition wmf_hi plane b j := Nat.min (64*(wmf_first plane b+j)+64) (S b*plane)-b*plane.
Definition wmf_frag plane b j := seq (wmf_lo plane b j) (wmf_hi plane b j-wmf_lo plane b j).
(** The slot count suffices for image [b] when its slots reach its last pixel. *)
Definition wmf_slots_ok plane slots b := S b*plane <= 64*(wmf_first plane b+slots).
(** The half-tile that writes slot [j]: its own half-tile, or for an empty slot past the image the half-tile of the
    image's last pixel. *)
Definition wmf_emitter plane b j := Nat.min (wmf_first plane b+j) (wmf_last plane b).

Local Lemma first_bounds plane b : 64*wmf_first plane b <= b*plane < 64*wmf_first plane b+64.
Proof.
  unfold wmf_first. pose proof (Nat.div_mod_eq (b*plane) 64).
  pose proof (Nat.mod_upper_bound (b*plane) 64 ltac:(lia)). lia.
Qed.

Lemma wmf_cover_prefix : forall plane b n, 0<plane ->
  concat (map (wmf_frag plane b) (seq 0 n)) =
  seq 0 (Nat.min (64*(wmf_first plane b+n)) (S b*plane)-b*plane).
Proof.
  intros plane b n Plane. pose proof (first_bounds plane b) as F.
  rewrite (Nat.mul_succ_l b plane). set (X:=b*plane) in *. set (f:=wmf_first plane b) in *.
  induction n as [|n IH].
  - cbn [seq map concat]. replace (Nat.min (64*(f+0)) (X+plane)-X) with 0 by lia. reflexivity.
  - rewrite seq_S, map_app, concat_app, IH. cbn [map concat]. rewrite app_nil_r.
    unfold wmf_frag,wmf_lo,wmf_hi. rewrite (Nat.mul_succ_l b plane), Nat.add_0_l. fold X f.
    destruct (Nat.lt_ge_cases (Nat.max (64*(f+n)) X-X) (Nat.min (64*(f+n)+64) (X+plane)-X)) as [Full|Empty].
    + replace (Nat.max (64*(f+n)) X-X) with (Nat.min (64*(f+n)) (X+plane)-X) by
        (destruct n; lia).
      assert (App:forall u v, seq 0 u++seq u v=seq 0 (u+v)) by (intros; rewrite seq_app; reflexivity).
      rewrite App. f_equal. lia.
    + replace (Nat.min (64*(f+n)+64) (X+plane)-X-(Nat.max (64*(f+n)) X-X)) with 0 by lia.
      cbn [seq]. rewrite app_nil_r. f_equal. destruct n; lia.
Qed.

Theorem wmf_cover : forall plane slots b, 0<plane -> wmf_slots_ok plane slots b ->
  concat (map (wmf_frag plane b) (seq 0 slots)) = seq 0 plane.
Proof.
  intros plane slots b Plane Ok. rewrite wmf_cover_prefix by exact Plane.
  unfold wmf_slots_ok in Ok. f_equal. rewrite (Nat.mul_succ_l b plane) in *. lia.
Qed.

(** The restated order visits the NCHW sites of row [b*oc + c] in increasing position order. *)
Corollary wmf_cover_sites : forall oc plane slots b c, 0<plane -> wmf_slots_ok plane slots b ->
  concat (map (fun j=>map (fun p=>wfold_channel_site oc plane b p c) (wmf_frag plane b j)) (seq 0 slots)) =
  wfold_order (fun p=>wfold_channel_site oc plane b p c) plane.
Proof.
  intros. unfold wfold_order. rewrite <-(wmf_cover plane slots b) by assumption.
  rewrite concat_map, map_map. reflexivity.
Qed.

Theorem wmf_slots_sufficient : forall plane b, 0<plane -> wmf_slots_ok plane ((plane+63)/64+1) b.
Proof.
  intros plane b Plane. unfold wmf_slots_ok. pose proof (first_bounds plane b).
  pose proof (Nat.div_mod_eq (plane+63) 64). pose proof (Nat.mod_upper_bound (plane+63) 64 ltac:(lia)).
  rewrite (Nat.mul_succ_l b plane). lia.
Qed.

Lemma wmf_frag_inside : forall plane b j p, In p (wmf_frag plane b j) ->
  p<plane /\ 64*(wmf_first plane b+j) <= b*plane+p < 64*(wmf_first plane b+j)+64.
Proof.
  intros plane b j p Member. unfold wmf_frag,wmf_lo,wmf_hi in Member. apply in_seq in Member.
  rewrite (Nat.mul_succ_l b plane) in Member. lia.
Qed.

(** A nonempty fragment is written by its own half-tile. *)
Lemma wmf_frag_emitter : forall plane b j p, In p (wmf_frag plane b j) ->
  wmf_emitter plane b j=wmf_first plane b+j.
Proof.
  intros plane b j p Member. destruct (wmf_frag_inside plane b j p Member) as [P [Lo Hi]].
  unfold wmf_emitter. apply Nat.min_l. unfold wmf_last.
  apply Nat.div_le_lower_bound; [lia|]. rewrite (Nat.mul_succ_l b plane). lia.
Qed.

Lemma wmf_frag_disjoint : forall plane b j k p, In p (wmf_frag plane b j) -> In p (wmf_frag plane b k) -> j=k.
Proof.
  intros plane b j k p A B. apply wmf_frag_inside in A as [_ A]. apply wmf_frag_inside in B as [_ B]. lia.
Qed.

(** ** The fold of a fragment and the restated source *)
Definition wmf_fold anchor (z:nat->Z) (ps:list nat) :=
  fold_left (fun acc p=>wfold_moment_step anchor acc (z p)) ps wfold_zero.
(** The restated two-level order for row [b*oc + c] of words [z] (indexed by local position): the [slots] fragment
    folds, then their in-order sum. *)
Definition wmf_source slots plane anchor (z:nat->Z) b :=
  wfold_pair_sum slots (fun j=>wmf_fold anchor z (wmf_frag plane b j)).
Definition wmf_pair_word (comp:nat) (pair:wfold_pair) : Z := if Nat.eqb comp 0 then fst pair else snd pair.
(** Stats' fold of one partial buffer: [count] slots in increasing order from [+0]. *)
Definition wmf_combine count (t:nat->Z) := wfold_indexed (fun k acc=>policy_add acc (t k)) 0%Z count.

Lemma wmf_fold_ext : forall anchor z z' ps, (forall p, In p ps -> z p=z' p) ->
  wmf_fold anchor z ps=wmf_fold anchor z' ps.
Proof.
  intros anchor z z' ps E. unfold wmf_fold. generalize wfold_zero.
  induction ps as [|p ps IH]; intros acc; [reflexivity|]. cbn [fold_left].
  rewrite E by (left; reflexivity). apply IH. intros q Q. apply E. right; exact Q.
Qed.

Lemma wmf_pair_sum_word : forall comp count f, comp<2 ->
  wmf_pair_word comp (wfold_pair_sum count f)=wmf_combine count (fun k=>wmf_pair_word comp (f k)).
Proof.
  intros comp count f Comp. unfold wfold_pair_sum,wmf_combine.
  induction count as [|k IH]; [destruct comp; reflexivity|].
  cbn [wfold_indexed]. rewrite <-IH. unfold wfold_pair_add,wmf_pair_word.
  destruct comp as [|[|]]; cbn; [reflexivity|reflexivity|lia].
Qed.

Lemma wmf_combine_ext : forall count t t', (forall k, k<count -> t k=t' k) -> wmf_combine count t=wmf_combine count t'.
Proof.
  unfold wmf_combine. induction count; intros t t' E; [reflexivity|]. cbn [wfold_indexed].
  rewrite E by lia. rewrite (IHcount t t') by (intros; apply E; lia). reflexivity.
Qed.

(** ** The tile half's partial stores *)
(** Half-tile [H = 2*t + half] writes, for every slot it emits, the fold of its accumulator rows
    [b*plane + p - 64*H] of channel [c] over the fragment, at [base + 2*idx b c j] ([t1]) and the next word
    ([t2]). [idx] is the package's slot layout (#17: [(b*oc + c)*slots + j]). *)
Definition wmf_tile_partials plane oc images slots base (idx:nat->nat->nat->nat) (anchor:nat->Z) t half
    (value:nat->nat->Z) : list (nat*Z) :=
  let H:=2*t+half in
  flat_map (fun b=>flat_map (fun c=>flat_map (fun j=>
    if Nat.eqb (wmf_emitter plane b j) H then
      let pair:=wmf_fold (anchor (b*oc+c)) (fun p=>value (b*plane+p-64*H) c) (wmf_frag plane b j) in
      [(base+2*idx b c j,fst pair);(base+2*idx b c j+1,snd pair)]
    else []) (seq 0 slots)) (seq 0 oc)) (seq 0 images).

(** A published partial word: component [comp] of slot [j] of row [b*oc + c] is the fragment fold of words that
    [raw] publishes at the fragment's NCHW sites. *)
Definition wmf_partial_words plane oc images slots base (idx:nat->nat->nat->nat) (anchor:nat->Z)
    (raw:list wfold_event) i word :=
  exists b c j comp, b<images /\ c<oc /\ j<slots /\ comp<2 /\ i=base+2*idx b c j+comp /\
  exists v:nat->Z, word=wmf_pair_word comp (wmf_fold (anchor (b*oc+c)) v (wmf_frag plane b j)) /\
    forall p, In p (wmf_frag plane b j) -> In (wfold_channel_site oc plane b p c,v p) raw.

Lemma wmf_partial_words_incl plane oc images slots base idx anchor raw raw' i word :
  incl raw raw' -> wmf_partial_words plane oc images slots base idx anchor raw i word ->
  wmf_partial_words plane oc images slots base idx anchor raw' i word.
Proof.
  intros Incl [b [c [j [comp [B [C [J [Comp [I [v [W Sites]]]]]]]]]]].
  exists b,c,j,comp. do 5 (split; [assumption|]). exists v. split; [exact W|].
  intros p P. apply Incl, Sites, P.
Qed.

Theorem wmf_tile_partial_words s g images slots base idx anchor t half value :
  tg_shape_validb s=true -> tg_out_d s=1 -> wc_linear g=true -> half<2 ->
  forall i word, In (i,word) (wmf_tile_partials (tg_out_plane s) (tg_out_channels s) images slots base idx anchor
    t half value) ->
  wmf_partial_words (tg_out_plane s) (tg_out_channels s) images slots base idx anchor
    (wc_unit_outputs s g (images*tg_out_channels s) t half value) i word.
Proof.
  intros Valid Depth Linear Half i word Store. unfold wmf_tile_partials in Store.
  set (plane:=tg_out_plane s) in *. set (oc:=tg_out_channels s) in *. set (H:=2*t+half) in *.
  apply in_flat_map in Store as [b [B Store]]. apply in_flat_map in Store as [c [C Store]].
  apply in_flat_map in Store as [j [J Store]]. apply in_seq in B, C, J.
  destruct (Nat.eqb_spec (wmf_emitter plane b j) H) as [Emit|]; [|contradiction].
  set (v:=fun p=>value (b*plane+p-64*H) c).
  assert (Sites:forall p, In p (wmf_frag plane b j) ->
    In (wfold_channel_site oc plane b p c,v p) (wc_unit_outputs s g (images*oc) t half value)).
  { intros p Member. pose proof (wmf_frag_emitter plane b j p Member) as Own.
    destruct (wmf_frag_inside plane b j p Member) as [P [Lo Hi]].
    rewrite Own in Emit. rewrite Emit in Lo, Hi.
    pose proof (wfold_tile_operand s g (images*oc) b p c value Valid Depth Linear P ltac:(unfold oc in *; lia)
      ltac:(unfold oc in *; nia)) as Site. cbv zeta in Site. fold plane oc in Site.
    set (q:=b*plane+p) in *.
    assert (Tile:q/128=t) by (symmetry; apply Nat.div_unique with (r:=64*half+(q-64*H)); unfold H in *; lia).
    assert (Slot:q mod 128=64*half+(q-64*H)) by (symmetry; apply Nat.mod_unique with (q:=t); unfold H in *; lia).
    rewrite Tile, Slot in Site.
    replace ((64*half+(q-64*H))/64) with half in Site by (apply Nat.div_unique with (r:=q-64*H); lia).
    replace ((64*half+(q-64*H)) mod 64) with (q-64*H) in Site by (apply Nat.mod_unique with (q:=half); lia).
    exact Site. }
  destruct Store as [Eq|[Eq|[]]]; injection Eq as <- <-.
  - exists b,c,j,0. repeat split; try lia. exists v. split; [reflexivity|exact Sites].
  - exists b,c,j,1. repeat split; try lia. exists v. split; [reflexivity|exact Sites].
Qed.

(** ** The fused machine *)
(** The fused store of a tile half: the conv's own [y] stores, unchanged, then its partial stores. *)
Definition wmf_tile_stores s g images slots base idx anchor t half (value:nat->nat->Z) :=
  wc_unit_outputs s g (images*tg_out_channels s) t half value ++
  wmf_tile_partials (tg_out_plane s) (tg_out_channels s) images slots base idx anchor t half value.

(** The guard-free machine's scheduler, staged operands and accumulator function; only the store list changes. *)
Definition wmf_fold_run native s g images plan grid w x slots base idx anchor :=
  let rows:=images*tg_out_channels s in
  wcv_run_with (wcv_step_with (wc_tiles s g rows) grid (wcf_staged s g rows plan w x)
    (wcf_unit_values native s g rows plan) (wmf_tile_stores s g images slots base idx anchor)).

(** The fused log holds every raw word, and each of its words is a raw word or a partial over raw words. *)
Definition wmf_covered s images slots base idx anchor (raw fused:list wfold_event) :=
  incl raw fused /\ forall i v, In (i,v) fused -> In (i,v) raw \/
    wmf_partial_words (tg_out_plane s) (tg_out_channels s) images slots base idx anchor raw i v.

Local Lemma cover_append s images slots base idx anchor raw fused ys ps :
  wmf_covered s images slots base idx anchor raw fused ->
  (forall i v, In (i,v) ps ->
    wmf_partial_words (tg_out_plane s) (tg_out_channels s) images slots base idx anchor ys i v) ->
  wmf_covered s images slots base idx anchor (rev ys++raw) (rev (ys++ps)++fused).
Proof.
  intros [Incl Old] New. rewrite rev_app_distr. split.
  - intros e E. apply in_app_or in E as [E|E].
    + apply in_or_app. left. apply in_or_app. right. exact E.
    + apply in_or_app. right. apply Incl, E.
  - intros i v Member. apply in_app_or in Member as [Member|Member].
    + apply in_app_or in Member as [M|M].
      * right. apply (wmf_partial_words_incl _ _ _ _ _ _ _ ys).
        { intros e E. apply in_or_app. left. apply (proj1 (in_rev _ _)). exact E. }
        apply New. apply (proj2 (in_rev _ _)). exact M.
      * left. apply in_or_app. left. exact M.
    + destruct (Old i v Member) as [R|P].
      * left. apply in_or_app. right. exact R.
      * right. eapply wmf_partial_words_incl; [|exact P]. intros e E. apply in_or_app. right. exact E.
Qed.

Theorem wmf_fold_run_raw native s g images plan grid w x slots base idx anchor :
  tg_shape_validb s=true -> tg_out_d s=1 -> wc_linear g=true ->
  forall actions start finish,wmf_fold_run native s g images plan grid w x slots base idx anchor actions start finish ->
  forall raw,wc_progress raw=wc_progress start ->
  wmf_covered s images slots base idx anchor (wc_log raw) (wc_log start) ->
  exists final,wcf_run native s g (images*tg_out_channels s) plan grid w x actions raw final /\
    wmf_covered s images slots base idx anchor (wc_log final) (wc_log finish).
Proof.
  intros Valid Depth Linear actions start finish Run. induction Run as [state|a acts state mid last Step Tail IH].
  - intros raw Same Cover. exists raw; split; [constructor|assumption].
  - intros raw Same Cover. destruct Step as [unit state ia ib value U t half T Staged Values].
    set (rows:=images*tg_out_channels s) in *.
    set (next:= {|wc_progress:=wc_set_progress (wc_progress state) unit (S (wc_progress state unit));
      wc_log:=rev (wc_unit_outputs s g rows t half value)++wc_log raw|}).
    assert (Next: wcf_step native s g rows plan grid w x unit raw next).
    { unfold next,t,half. rewrite <-Same. econstructor; cbv zeta; rewrite ?Same; eassumption. }
    destruct (IH next eq_refl) as [final [Runs Words]].
    { cbn [wc_log next]. unfold wmf_tile_stores. apply cover_append; [exact Cover|].
      apply wmf_tile_partial_words; try assumption. apply Nat.mod_upper_bound; lia. }
    exists final; split; [econstructor; eassumption|exact Words].
Qed.

(** The run-level stage relation of the fused store: every run from [wc_initial] has a guard-free run with the
    same actions whose log the fused log contains, and every published word is a raw [y] word or a fragment fold of
    raw [y] words. The raw run is an ordinary [wcf_run], so its words are related to the source chain within the
    profile's budget by [wc_initial_run_outputs_related_at] (with [wcx_run_guarded_below]), as in
    [WgmmaFoldMachine.wcm_machine_words_at]; this statement carries no device hypothesis. *)
Theorem wmf_machine_words_at : forall native s g images plan grid w x slots base idx anchor actions final,
  tg_shape_validb s=true -> tg_out_d s=1 -> wc_linear g=true ->
  wmf_fold_run native s g images plan grid w x slots base idx anchor actions wc_initial final ->
  exists raw, wcf_run native s g (images*tg_out_channels s) plan grid w x actions wc_initial raw /\
  incl (wc_log raw) (wc_log final) /\
  (forall i out, In (i,out) (wc_log final) -> In (i,out) (wc_log raw) \/
    wmf_partial_words (tg_out_plane s) (tg_out_channels s) images slots base idx anchor (wc_log raw) i out).
Proof.
  intros native s g images plan grid w x slots base idx anchor actions final Shape D Linear Run.
  destruct (wmf_fold_run_raw native s g images plan grid w x slots base idx anchor Shape D Linear
    actions wc_initial final Run wc_initial eq_refl) as [raw [Runs [Incl Cover]]].
  { split; [intros e E; inversion E|intros i v E; inversion E]. }
  exists raw; split; [exact Runs|]. split; [exact Incl|exact Cover].
Qed.

(** ** The fused machine over [rows] conv rows (the printed kernel's guard [r < rows])
    The printed kernel stores the pair of row [r] and slot [j] only for an active row, at
    [base + 2*(r*slots + j)] (the #17 slot layout), with the anchor of row [r]. Every statement above has its
    whole-image counterpart; here an image may be partial. *)
Definition wmf_tile_partials_rows plane oc rows slots base (anchor:nat->Z) t half (value:nat->nat->Z) : list (nat*Z) :=
  let H:=2*t+half in
  flat_map (fun r=>let b:=r/oc in let c:=r mod oc in flat_map (fun j=>
    if Nat.eqb (wmf_emitter plane b j) H then
      let pair:=wmf_fold (anchor r) (fun p=>value (b*plane+p-64*H) c) (wmf_frag plane b j) in
      [(base+2*(r*slots+j),fst pair);(base+2*(r*slots+j)+1,snd pair)]
    else []) (seq 0 slots)) (seq 0 rows).

(** A published partial word of an active row: component [comp] of slot [j] of row [r] is the fragment fold of words
    that [raw] publishes at the fragment's NCHW sites of row [r]. *)
Definition wmf_rows_partial_words plane oc rows slots base (anchor:nat->Z) (raw:list wfold_event) i word :=
  exists r j comp, r<rows /\ j<slots /\ comp<2 /\ i=base+2*(r*slots+j)+comp /\
  exists v:nat->Z, word=wmf_pair_word comp (wmf_fold (anchor r) v (wmf_frag plane (r/oc) j)) /\
    forall p, In p (wmf_frag plane (r/oc) j) -> In (wfold_channel_site oc plane (r/oc) p (r mod oc),v p) raw.

Lemma wmf_rows_partial_words_incl plane oc rows slots base anchor raw raw' i word :
  incl raw raw' -> wmf_rows_partial_words plane oc rows slots base anchor raw i word ->
  wmf_rows_partial_words plane oc rows slots base anchor raw' i word.
Proof.
  intros Incl [r [j [comp [R [J [Comp [I [v [W Sites]]]]]]]]].
  exists r,j,comp. do 4 (split; [assumption|]). exists v. split; [exact W|].
  intros p P. apply Incl, Sites, P.
Qed.

Theorem wmf_tile_partial_words_rows s g rows slots base anchor t half value :
  tg_shape_validb s=true -> tg_out_d s=1 -> wc_linear g=true -> 0<tg_out_channels s -> half<2 ->
  forall i word, In (i,word) (wmf_tile_partials_rows (tg_out_plane s) (tg_out_channels s) rows slots base anchor
    t half value) ->
  wmf_rows_partial_words (tg_out_plane s) (tg_out_channels s) rows slots base anchor
    (wc_unit_outputs s g rows t half value) i word.
Proof.
  intros Valid Depth Linear OC0 Half i word Store. unfold wmf_tile_partials_rows in Store.
  set (plane:=tg_out_plane s) in *. set (oc:=tg_out_channels s) in *. set (H:=2*t+half) in *.
  apply in_flat_map in Store as [r [R Store]]. apply in_flat_map in Store as [j [J Store]].
  apply in_seq in R, J.
  set (b:=r/oc) in *. set (c:=r mod oc) in *.
  assert (OC:0<oc) by exact OC0.
  assert (C:c<oc) by (apply Nat.mod_upper_bound; lia).
  assert (Row:b*oc+c=r) by (unfold b,c; rewrite Nat.mul_comm; symmetry; apply Nat.div_mod; lia).
  destruct (Nat.eqb_spec (wmf_emitter plane b j) H) as [Emit|]; [|contradiction].
  set (v:=fun p=>value (b*plane+p-64*H) c).
  assert (Sites:forall p, In p (wmf_frag plane b j) ->
    In (wfold_channel_site oc plane b p c,v p) (wc_unit_outputs s g rows t half value)).
  { intros p Member. pose proof (wmf_frag_emitter plane b j p Member) as Own.
    destruct (wmf_frag_inside plane b j p Member) as [P [Lo Hi]].
    rewrite Own in Emit. rewrite Emit in Lo, Hi.
    pose proof (wfold_tile_operand s g rows b p c value Valid Depth Linear P C ltac:(fold oc; lia)) as Site.
    cbv zeta in Site. fold plane oc in Site.
    set (q:=b*plane+p) in *.
    assert (Tile:q/128=t) by (symmetry; apply Nat.div_unique with (r:=64*half+(q-64*H)); unfold H in *; lia).
    assert (Slot:q mod 128=64*half+(q-64*H)) by (symmetry; apply Nat.mod_unique with (q:=t); unfold H in *; lia).
    rewrite Tile, Slot in Site.
    replace ((64*half+(q-64*H))/64) with half in Site by (apply Nat.div_unique with (r:=q-64*H); lia).
    replace ((64*half+(q-64*H)) mod 64) with (q-64*H) in Site by (apply Nat.mod_unique with (q:=half); lia).
    exact Site. }
  destruct Store as [Eq|[Eq|[]]]; injection Eq as <- <-.
  - exists r,j,0. repeat split; try lia. exists v. split; [reflexivity|exact Sites].
  - exists r,j,1. repeat split; try lia. exists v. split; [reflexivity|exact Sites].
Qed.

Definition wmf_tile_stores_rows s g rows slots base anchor t half (value:nat->nat->Z) :=
  wc_unit_outputs s g rows t half value ++
  wmf_tile_partials_rows (tg_out_plane s) (tg_out_channels s) rows slots base anchor t half value.

Definition wmf_fold_run_rows native s g rows plan grid w x slots base anchor :=
  wcv_run_with (wcv_step_with (wc_tiles s g rows) grid (wcf_staged s g rows plan w x)
    (wcf_unit_values native s g rows plan) (wmf_tile_stores_rows s g rows slots base anchor)).

Definition wmf_covered_rows s rows slots base anchor (raw fused:list wfold_event) :=
  incl raw fused /\ forall i v, In (i,v) fused -> In (i,v) raw \/
    wmf_rows_partial_words (tg_out_plane s) (tg_out_channels s) rows slots base anchor raw i v.

Local Lemma cover_append_rows s rows slots base anchor raw fused ys ps :
  wmf_covered_rows s rows slots base anchor raw fused ->
  (forall i v, In (i,v) ps ->
    wmf_rows_partial_words (tg_out_plane s) (tg_out_channels s) rows slots base anchor ys i v) ->
  wmf_covered_rows s rows slots base anchor (rev ys++raw) (rev (ys++ps)++fused).
Proof.
  intros [Incl Old] New. rewrite rev_app_distr. split.
  - intros e E. apply in_app_or in E as [E|E].
    + apply in_or_app. left. apply in_or_app. right. exact E.
    + apply in_or_app. right. apply Incl, E.
  - intros i v Member. apply in_app_or in Member as [Member|Member].
    + apply in_app_or in Member as [M|M].
      * right. apply (wmf_rows_partial_words_incl _ _ _ _ _ _ ys).
        { intros e E. apply in_or_app. left. apply (proj1 (in_rev _ _)). exact E. }
        apply New. apply (proj2 (in_rev _ _)). exact M.
      * left. apply in_or_app. left. exact M.
    + destruct (Old i v Member) as [R|P].
      * left. apply in_or_app. right. exact R.
      * right. eapply wmf_rows_partial_words_incl; [|exact P]. intros e E. apply in_or_app. right. exact E.
Qed.

Theorem wmf_fold_run_rows_raw native s g rows plan grid w x slots base anchor :
  tg_shape_validb s=true -> tg_out_d s=1 -> wc_linear g=true -> 0<tg_out_channels s ->
  forall actions start finish,wmf_fold_run_rows native s g rows plan grid w x slots base anchor actions start finish ->
  forall raw,wc_progress raw=wc_progress start ->
  wmf_covered_rows s rows slots base anchor (wc_log raw) (wc_log start) ->
  exists final,wcf_run native s g rows plan grid w x actions raw final /\
    wmf_covered_rows s rows slots base anchor (wc_log final) (wc_log finish).
Proof.
  intros Valid Depth Linear OC actions start finish Run. induction Run as [state|a acts state mid last Step Tail IH].
  - intros raw Same Cover. exists raw; split; [constructor|assumption].
  - intros raw Same Cover. destruct Step as [unit state ia ib value U t half T Staged Values].
    set (next:= {|wc_progress:=wc_set_progress (wc_progress state) unit (S (wc_progress state unit));
      wc_log:=rev (wc_unit_outputs s g rows t half value)++wc_log raw|}).
    assert (Next: wcf_step native s g rows plan grid w x unit raw next).
    { unfold next,t,half. rewrite <-Same. econstructor; cbv zeta; rewrite ?Same; eassumption. }
    destruct (IH next eq_refl) as [final [Runs Words]].
    { cbn [wc_log next]. unfold wmf_tile_stores_rows. apply cover_append_rows; [exact Cover|].
      apply wmf_tile_partial_words_rows; try assumption. apply Nat.mod_upper_bound; lia. }
    exists final; split; [econstructor; eassumption|exact Words].
Qed.

(** The run-level relation over [rows]: every run from [wc_initial] has a guard-free run with the same actions whose
    log the fused log contains; every published word is a raw [y] word or a fragment fold of raw [y] words of an
    active row. No device hypothesis. *)
Theorem wmf_machine_words_rows_at : forall native s g rows plan grid w x slots base anchor actions final,
  tg_shape_validb s=true -> tg_out_d s=1 -> wc_linear g=true -> 0<tg_out_channels s ->
  wmf_fold_run_rows native s g rows plan grid w x slots base anchor actions wc_initial final ->
  exists raw, wcf_run native s g rows plan grid w x actions wc_initial raw /\
  incl (wc_log raw) (wc_log final) /\
  (forall i out, In (i,out) (wc_log final) -> In (i,out) (wc_log raw) \/
    wmf_rows_partial_words (tg_out_plane s) (tg_out_channels s) rows slots base anchor (wc_log raw) i out).
Proof.
  intros native s g rows plan grid w x slots base anchor actions final Shape D Linear OC Run.
  destruct (wmf_fold_run_rows_raw native s g rows plan grid w x slots base anchor Shape D Linear OC
    actions wc_initial final Run wc_initial eq_refl) as [raw [Runs [Incl Cover]]].
  { split; [intros e E; inversion E|intros i v E; inversion E]. }
  exists raw; split; [exact Runs|]. split; [exact Incl|exact Cover].
Qed.

(** With the device relation: every raw word is within the profile's budget of the source chain
    ([wc_initial_run_outputs_related_at] under the guard-free precondition). *)
Theorem wmf_machine_words_budget_at : forall params, tc_profile_admissible params ->
  forall native s g rows plan grid w x slots base anchor actions final,
  wgmma_tf32_numerical_conformance params native -> tg_shape_validb s=true -> tg_out_d s=1 -> wc_linear g=true ->
  0<tg_out_channels s -> tc_words_valid w -> tc_words_valid x -> wcf_precondition true s rows w x ->
  wmf_fold_run_rows native s g rows plan grid w x slots base anchor actions wc_initial final ->
  exists raw, wcf_run native s g rows plan grid w x actions wc_initial raw /\ incl (wc_log raw) (wc_log final) /\
  (forall i out, In (i,out) (wc_log final) -> In (i,out) (wc_log raw) \/
    wmf_rows_partial_words (tg_out_plane s) (tg_out_channels s) rows slots base anchor (wc_log raw) i out) /\
  forall j word, In (j,word) (wc_log raw) -> wc_published_related params s w x rows j word.
Proof.
  intros params Profile native s g rows plan grid w x slots base anchor actions final Device Shape D Linear OC W X Pre Run.
  destruct (wmf_machine_words_rows_at native s g rows plan grid w x slots base anchor actions final Shape D Linear OC Run)
    as [raw [Runs [Incl Cover]]].
  exists raw; split; [exact Runs|]. split; [exact Incl|]. split; [exact Cover|].
  apply (wc_initial_run_outputs_related_at params Profile native s g rows plan grid w x actions raw Shape W X Device).
  exact (wcx_run_guarded_below native true s g _ plan grid w x actions raw W X Pre Runs).
Qed.

(** ** The combine *)
(** One witness for all slots of a row: the fragments are disjoint, so the slot witnesses glue without choice. *)
Lemma wmf_dense : forall comp oc plane anchor b c (t:nat->Z) raw n,
  (forall j, j<n -> exists v:nat->Z, t j=wmf_pair_word comp (wmf_fold anchor v (wmf_frag plane b j)) /\
    forall p, In p (wmf_frag plane b j) -> In (wfold_channel_site oc plane b p c,v p) raw) ->
  exists y:nat->Z, (forall j, j<n -> t j=wmf_pair_word comp (wmf_fold anchor y (wmf_frag plane b j))) /\
    forall j p, j<n -> In p (wmf_frag plane b j) -> In (wfold_channel_site oc plane b p c,y p) raw.
Proof.
  intros comp oc plane anchor b c t raw n. induction n as [|n IH]; intros Slots.
  - exists (fun _=>0%Z). split; intros; lia.
  - destruct IH as [y [Words Sites]]. { intros j J. apply Slots. lia. }
    destruct (Slots n ltac:(lia)) as [v [Word Site]].
    set (inside:=fun p=>andb (Nat.leb (wmf_lo plane b n) p) (Nat.ltb p (wmf_hi plane b n))).
    assert (Inside:forall p, inside p=true <-> In p (wmf_frag plane b n)).
    { intros p. unfold inside,wmf_frag. rewrite in_seq, Bool.andb_true_iff, Nat.leb_le, Nat.ltb_lt. lia. }
    exists (fun p=>if inside p then v p else y p). split.
    + intros j J. destruct (Nat.eq_dec j n) as [->|Other].
      * rewrite Word. f_equal. apply wmf_fold_ext. intros p P. apply Inside in P. rewrite P. reflexivity.
      * rewrite (Words j ltac:(lia)). f_equal. apply wmf_fold_ext. intros p P.
        destruct (inside p) eqn:I; [|reflexivity]. apply Inside in I.
        pose proof (wmf_frag_disjoint plane b j n p P I). lia.
    + intros j p J P. destruct (inside p) eqn:I.
      * apply Inside in I. apply Site, I.
      * destruct (Nat.eq_dec j n) as [->|Other]; [apply Inside in P; congruence|].
        apply (Sites j); [lia|exact P].
Qed.

(** Stats' in-order fold of the [slots] published partials of row [b*oc + c] (component [comp]: [t1] or [t2]) is
    the restated two-level source fold of words that [raw] publishes at every position of the plane. *)
Theorem wmf_stats_published : forall comp oc plane slots anchor b c (t:nat->Z) raw,
  comp<2 -> 0<plane -> wmf_slots_ok plane slots b ->
  (forall j, j<slots -> exists v:nat->Z, t j=wmf_pair_word comp (wmf_fold anchor v (wmf_frag plane b j)) /\
    forall p, In p (wmf_frag plane b j) -> In (wfold_channel_site oc plane b p c,v p) raw) ->
  exists y:nat->Z, wmf_combine slots t=wmf_pair_word comp (wmf_source slots plane anchor y b) /\
    forall p, p<plane -> In (wfold_channel_site oc plane b p c,y p) raw.
Proof.
  intros comp oc plane slots anchor b c t raw Comp Plane Ok Slots.
  destruct (wmf_dense comp oc plane anchor b c t raw slots Slots) as [y [Words Sites]].
  exists y. split.
  - unfold wmf_source. rewrite wmf_pair_sum_word by exact Comp. apply wmf_combine_ext. exact Words.
  - intros p P. assert (Cover:In p (concat (map (wmf_frag plane b) (seq 0 slots)))).
    { rewrite wmf_cover by assumption. apply in_seq. lia. }
    apply in_concat in Cover as [l [L M]]. apply in_map_iff in L as [j [<- J]]. apply in_seq in J.
    apply (Sites j); [lia|exact M].
Qed.

(** The slot words a published log provides: component [comp] of every slot [j < slots] of row [b*oc + c] is a
    published partial at its own address ([idx] injective, partial addresses above the [y] addresses). *)
Definition wmf_slot_published plane oc images slots base (idx:nat->nat->nat->nat) anchor raw comp b c (t:nat->Z) :=
  forall j, j<slots -> exists b' c' j' comp', b'<images /\ c'<oc /\ j'<slots /\ comp'<2 /\
    base+2*idx b c j+comp=base+2*idx b' c' j'+comp' /\
    exists v:nat->Z, t j=wmf_pair_word comp' (wmf_fold (anchor (b'*oc+c')) v (wmf_frag plane b' j')) /\
      forall p, In p (wmf_frag plane b' j') -> In (wfold_channel_site oc plane b' p c',v p) raw.

(** With an injective slot layout, a published slot word is the partial of its own slot. *)
Corollary wmf_stats_slots : forall comp oc plane images slots base (idx:nat->nat->nat->nat) anchor raw b c t,
  (forall b c j b' c' j', b<images -> c<oc -> j<slots -> b'<images -> c'<oc -> j'<slots ->
    idx b c j=idx b' c' j' -> b=b' /\ c=c' /\ j=j') ->
  comp<2 -> b<images -> c<oc -> 0<plane -> wmf_slots_ok plane slots b ->
  wmf_slot_published plane oc images slots base idx anchor raw comp b c t ->
  exists y:nat->Z, wmf_combine slots t=wmf_pair_word comp (wmf_source slots plane (anchor (b*oc+c)) y b) /\
    forall p, p<plane -> In (wfold_channel_site oc plane b p c,y p) raw.
Proof.
  intros comp oc plane images slots base idx anchor raw b c t Inj Comp B C Plane Ok Published.
  apply wmf_stats_published; try assumption. intros j J.
  destruct (Published j J) as [b' [c' [j' [comp' [B' [C' [J' [Comp' [Eq [v [W S]]]]]]]]]]].
  assert (Same:idx b c j=idx b' c' j' /\ comp=comp') by lia. destruct Same as [Same <-].
  destruct (Inj b c j b' c' j' B C J B' C' J' Same) as [<- [<- <-]]. exists v. split; assumption.
Qed.

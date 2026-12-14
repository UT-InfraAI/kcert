(** Runs of the balanced last-wave machine (spec/machine/OrderedTileGemmBalanced.v):
    a finished run exists, every maximal run is finished, and a finished run
    publishes every active output exactly once with its declared chain and
    nothing else.

    The two regions are machines of spec/machine/OrderedTileGemm.v, so their
    geometry, keys and covers are those of OrderedTileRuns.v; this file adds the
    shift of the bottom region (its rows are [R1 + r'], its words are shifted by
    [R1*N]) and the structural lemmas about the combined grid. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Arith.Arith Lia ZArith.ZArith Sorting.Permutation.
From Kcert.Spec.machine Require Import OrderedTileGemm OrderedTileGemmBalanced.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry OrderedTileValue OrderedTileRuns.
Import ListNotations.
Open Scope nat_scope.

Lemma gb_fm_map : forall (X Y Z:Type) (f:Y->list Z) (g:X->Y) l,flat_map f (map g l)=flat_map (fun x=>f (g x)) l.
Proof. intros X Y Z f g l;induction l as [|a l IH];cbn;[reflexivity|rewrite IH;reflexivity]. Qed.
Lemma gb_map_fm : forall (X Y Z:Type) (f:X->list Y) (g:Y->Z) l,map g (flat_map f l)=flat_map (fun x=>map g (f x)) l.
Proof. intros X Y Z f g l;induction l as [|a l IH];cbn;[reflexivity|rewrite map_app,IH;reflexivity]. Qed.
Lemma gb_fm_ext_in : forall (X Y:Type) (f g:X->list Y) l,(forall x,In x l -> f x=g x) -> flat_map f l=flat_map g l.
Proof.
  intros X Y f g l;induction l as [|a l IH];intros Same;cbn;[reflexivity|].
  rewrite (Same a (or_introl eq_refl)),IH;[reflexivity|intros x M;apply Same;right;exact M].
Qed.
Lemma gb_fold_ext_in : forall (X Y:Type) (f g:Y->X->Y) l a,(forall acc x,In x l -> f acc x=g acc x) ->
  fold_left f l a=fold_left g l a.
Proof.
  intros X Y f g l;induction l as [|x l IH];intros a Same;cbn;[reflexivity|].
  rewrite (Same a x (or_introl eq_refl));apply IH;intros acc y M;apply Same;right;exact M.
Qed.

(** The bottom region's words are the source's words of the row [R1] further on. *)
Lemma gb_bottom_output : forall s t1 r1 A B kact r c,
  gt_a_transposed (gt_operands s)=false -> gt_a_batched (gt_operands s)=false -> gt_batch_rows (gt_operands s)=0 ->
  gt_mask s=GtMaskNone ->
  gt_output (gb_bottom s t1 r1) (gb_bottom_a s t1 r1 A) B kact r c=gt_output s A B kact (r+gb_split t1 r1) c.
Proof.
  intros s t1 r1 A B kact r c At Ab Rb Mask.
  unfold gt_output;cbn [gb_bottom gt_mask];rewrite Mask;cbn [gt_keepb].
  unfold gt_chain;apply gb_fold_ext_in;intros acc k _.
  assert (Step:gt_step (gb_bottom s t1 r1)=gt_step s) by reflexivity;rewrite Step;f_equal.
  - assert (E1:gt_a_index (gb_bottom s t1 r1) r k=r*gt_pitch s+k)
      by (unfold gt_a_index;cbn [gb_bottom gt_operands];rewrite At,Ab;reflexivity).
    assert (E2:gt_a_index s (r+gb_split t1 r1) k=(r+gb_split t1 r1)*gt_pitch s+k)
      by (unfold gt_a_index;rewrite At,Ab;reflexivity).
    unfold gb_bottom_a;rewrite E1,E2;f_equal;rewrite Nat.mul_add_distr_r;lia.
  - unfold gt_b_index;cbn [gb_bottom gt_operands];rewrite Rb;reflexivity.
Qed.

Section Runs.
Variable s:gt_shape.
Variables t1 t2:gt_tile.
Variable r1:nat.
Variables A B:nat->Z.
Variables rows kact:nat.
Hypothesis G1:gt_geometry (gb_top s t1 r1) t1.
Hypothesis G2:gt_geometry (gb_bottom s t1 r1) t2.
Hypothesis Threads:gt_threads t1=gt_threads t2.
Hypothesis ANotT:gt_a_transposed (gt_operands s)=false.
Hypothesis ANotB:gt_a_batched (gt_operands s)=false.
Hypothesis NotBatched:gt_batch_rows (gt_operands s)=0.
Hypothesis Unmasked:gt_mask s=GtMaskNone.
Hypothesis Rows:rows<=gt_rows_cap s.
Hypothesis Split:gb_split t1 r1<=gt_rows_cap s.

Local Notation top := (gb_top s t1 r1).
Local Notation bottom := (gb_bottom s t1 r1).
Local Notation R1 := (gb_split t1 r1).
Local Notation N := (gt_columns s).
Local Notation GT := (gt_grid top t1).
Local Notation GB := (gt_grid bottom t2).
Local Notation rows1 := (Nat.min rows R1).
Local Notation rows2 := (rows-R1).
Local Notation A2 := (gb_bottom_a s t1 r1 A).

Definition gb_outputs (p:nat*nat) := gb_thread_outputs s t1 t2 r1 A B rows kact (fst p) (snd p).
Definition gb_shift (p:nat*nat) : nat*nat := (gt_grid (gb_top s t1 r1) t1+fst p,snd p).
Definition gb_pairs := gt_pairs (gb_top s t1 r1) t1++map gb_shift (gt_pairs (gb_bottom s t1 r1) t2).
Definition gb_all := flat_map gb_outputs gb_pairs.

Lemma gb_pairs_member : forall tile tid,In (tile,tid) gb_pairs <-> tile<gb_grid s t1 t2 r1 /\ tid<gt_threads t1.
Proof.
  intros tile tid;unfold gb_pairs,gb_grid;rewrite in_app_iff,in_map_iff.
  rewrite (gt_pairs_member top t1 0 (Nat.le_0_l _)).
  split.
  - intros [[Tile Tid]|[[tile' tid'] [E M]]].
    + lia.
    + unfold gb_shift in E;cbn [fst snd] in E;injection E as <- <-.
      apply (gt_pairs_member bottom t2 0 (Nat.le_0_l _)) in M as [Tile Tid];cbn [fst snd];lia.
  - intros [Tile Tid].
    destruct (Nat.lt_ge_cases tile GT) as [Low|High];[left;lia|right].
    exists (tile-GT,tid);split.
    + unfold gb_shift;cbn [fst snd];f_equal;lia.
    + apply (gt_pairs_member bottom t2 0 (Nat.le_0_l _));cbn [fst snd];split;lia.
Qed.

Lemma gb_pairs_nodup : NoDup gb_pairs.
Proof.
  unfold gb_pairs;apply NoDup_app.
  - apply gt_pairs_nodup.
  - apply gt_nodup_map_injective;[|apply gt_pairs_nodup].
    intros [a b] [c d] E;unfold gb_shift in E;cbn [fst snd] in E;injection E as E1 E2;f_equal;lia.
  - intros [tile tid] Here There.
    apply (gt_pairs_member top t1 0 (Nat.le_0_l _)) in Here as [Tile _].
    apply in_map_iff in There as [[a b] [E _]];unfold gb_shift in E;cbn [fst snd] in E;injection E as E1 E2.
    lia.
Qed.

Lemma gb_outputs_top : forall p,In p (gt_pairs top t1) ->
  gb_outputs p=gt_outputs top t1 A B rows1 kact p.
Proof.
  intros [tile tid] M;apply (gt_pairs_member top t1 0 (Nat.le_0_l _)) in M as [Tile _].
  unfold gb_outputs,gb_thread_outputs,gt_outputs;cbn [fst snd].
  destruct (Nat.ltb_spec tile GT);[reflexivity|lia].
Qed.
Lemma gb_outputs_bottom : forall p,
  gb_outputs (gb_shift p)=map (fun q=>(fst q+R1*N,snd q)) (gt_outputs bottom t2 A2 B rows2 kact p).
Proof.
  intros [tile tid];unfold gb_outputs,gb_shift,gb_thread_outputs,gt_outputs;cbn [fst snd].
  destruct (Nat.ltb_spec (GT+tile) GT);[lia|].
  replace (GT+tile-GT) with tile by lia;reflexivity.
Qed.

Lemma gb_all_parts : gb_all=gt_all top t1 A B rows1 kact++
  map (fun q=>(fst q+R1*N,snd q)) (gt_all bottom t2 A2 B rows2 kact).
Proof.
  unfold gb_all,gb_pairs,gt_all;rewrite flat_map_app;f_equal.
  - apply gb_fm_ext_in;intros p M;exact (gb_outputs_top p M).
  - rewrite gb_fm_map,gb_map_fm;apply gb_fm_ext_in;intros p _;apply gb_outputs_bottom.
Qed.

Lemma gb_rows1 : rows1<=gt_rows_cap top.
Proof. cbn [gb_top gt_rows_cap];apply Nat.le_min_r. Qed.
Lemma gb_rows2 : rows2<=gt_rows_cap bottom.
Proof. cbn [gb_bottom gt_rows_cap];lia. Qed.

Theorem gb_all_keys_distinct : NoDup (map fst gb_all).
Proof.
  rewrite gb_all_parts,map_app,map_map;apply NoDup_app.
  - exact (gt_all_keys_distinct top t1 A B rows1 kact G1 gb_rows1).
  - change (NoDup (map (fun x:nat*Z=>fst x+R1*N) (gt_all bottom t2 A2 B rows2 kact))).
    rewrite <-(map_map fst (fun x:nat=>x+R1*N)).
    apply gt_nodup_map_injective with (f:=fun x:nat=>x+R1*N);[intros x y E;lia|].
    exact (gt_all_keys_distinct bottom t2 A2 B rows2 kact G2 gb_rows2).
  - intros k Here There.
    apply in_map_iff in Here as [[i w] [E M]];cbn [fst] in E;subst k.
    apply in_map_iff in There as [[i' w'] [E' M']];cbn [fst snd] in E'.
    pose proof (gt_all_active top t1 A B rows1 kact G1 gb_rows1 i w M) as Low.
    assert (R:rows1*N<=R1*N) by (apply Nat.mul_le_mono_r;apply Nat.le_min_r).
    cbn [gt_columns gb_top] in Low;lia.
Qed.

Theorem gb_all_active : forall index word,In (index,word) gb_all -> index<rows*N.
Proof.
  intros index word M;rewrite gb_all_parts in M;apply in_app_iff in M as [M|M].
  - pose proof (gt_all_active top t1 A B rows1 kact G1 gb_rows1 index word M) as Low.
    assert (R:rows1*N<=rows*N) by (apply Nat.mul_le_mono_r;apply Nat.le_min_l).
    cbn [gt_columns gb_top] in Low;lia.
  - apply in_map_iff in M as [[i w] [E M]];cbn in E;injection E as <- <-.
    pose proof (gt_all_active bottom t2 A2 B rows2 kact G2 gb_rows2 i w M) as Low.
    cbn [gt_columns gb_bottom] in Low.
    destruct (Nat.le_gt_cases R1 rows) as [Le|Gt].
    + rewrite Nat.mul_sub_distr_r in Low.
      assert (R1*N<=rows*N) by (apply Nat.mul_le_mono_r;exact Le);lia.
    + assert (E0:rows-R1=0) by lia;rewrite E0 in Low;lia.
Qed.

Theorem gb_all_cover : forall r c,r<rows -> c<N -> In (r*N+c,gt_output s A B kact r c) gb_all.
Proof.
  intros r c R C;rewrite gb_all_parts;apply in_app_iff.
  destruct (Nat.lt_ge_cases r R1) as [Low|High].
  - left.
    pose proof (gt_all_cover top t1 A B rows1 kact G1 gb_rows1 r c ltac:(lia) C) as In1.
    exact In1.
  - right.
    pose proof (gt_all_cover bottom t2 A2 B rows2 kact G2 gb_rows2 (r-R1) c ltac:(lia) C) as In2.
    apply in_map_iff;exists ((r-R1)*N+c,gt_output bottom A2 B kact (r-R1) c);split.
    + cbn [fst snd].
      rewrite (gb_bottom_output s t1 r1 A B kact (r-R1) c ANotT ANotB NotBatched Unmasked).
      assert (Er:r-R1+R1=r) by lia;rewrite Er.
      assert (Ei:(r-R1)*N+c+R1*N=r*N+c).
      { rewrite Nat.mul_sub_distr_r;assert (R1*N<=r*N) by (apply Nat.mul_le_mono_r;exact High);lia. }
      rewrite Ei;reflexivity.
    + exact In2.
Qed.

(** ** Reachable states *)
Definition gb_inv (state:gt_state) := exists done,NoDup done /\
  (forall p,In p done -> fst p<gb_grid s t1 t2 r1 /\ snd p<gt_threads t1) /\
  (forall tile tid,gt_done state tile tid=true <-> In (tile,tid) done) /\
  Permutation (gt_log state) (flat_map gb_outputs done).

Lemma gb_initial_inv : gb_inv gt_initial.
Proof.
  exists [];split;[constructor|split;[intros p []|split;[intros tile tid;cbn;split;[discriminate|intros []]|constructor]]].
Qed.
Lemma gb_step_inv : forall action state next,
  gb_machine_step s t1 t2 r1 A B rows kact action state next -> gb_inv state -> gb_inv next.
Proof.
  intros action state next Step [done [Distinct [Valid [Done Log]]]].
  inversion Step as [tile tid ? Tile Tid Fresh];subst.
  exists ((tile,tid)::done);split;[constructor;[intros M;apply Done in M;congruence|exact Distinct]|].
  split;[intros p [<-|M];[cbn;split;assumption|exact (Valid p M)]|].
  split.
  - intros tile' tid';cbn [gt_done];unfold gt_mark.
    destruct (Nat.eqb_spec tile' tile) as [->|Other];destruct (Nat.eqb_spec tid' tid) as [->|Other'];cbn [andb].
    + split;[intros _;left;reflexivity|reflexivity].
    + rewrite Done;split;[intros M;right;exact M|intros [E|M];[inversion E;congruence|exact M]].
    + rewrite Done;split;[intros M;right;exact M|intros [E|M];[inversion E;congruence|exact M]].
    + rewrite Done;split;[intros M;right;exact M|intros [E|M];[inversion E;congruence|exact M]].
  - cbn [gt_log flat_map];unfold gb_outputs at 1;cbn [fst snd].
    apply Permutation_app;[apply Permutation_sym,Permutation_rev|exact Log].
Qed.
Lemma gb_run_inv : forall actions state final,
  gb_run s t1 t2 r1 A B rows kact actions state final -> gb_inv state -> gb_inv final.
Proof.
  intros actions state final Run;induction Run as [|action actions state middle final Step Run IH];[tauto|].
  intros Inv;apply IH,(gb_step_inv _ _ _ Step Inv).
Qed.

Theorem gb_maximal_finished : forall state,
  (forall action next,~gb_machine_step s t1 t2 r1 A B rows kact action state next) -> gb_finished s t1 t2 r1 state.
Proof.
  intros state Maximal tile tid Tile Tid.
  destruct (gt_done state tile tid) eqn:Done;[reflexivity|].
  exfalso;apply (Maximal (tile,tid) _ (GbStep s t1 t2 r1 A B rows kact tile tid state Tile Tid Done)).
Qed.

Lemma gb_run_through : forall pending state,NoDup pending ->
  (forall p,In p pending -> fst p<gb_grid s t1 t2 r1 /\ snd p<gt_threads t1 /\ gt_done state (fst p) (snd p)=false) ->
  exists final,gb_run s t1 t2 r1 A B rows kact pending state final /\
    forall tile tid,gt_done final tile tid=true <-> gt_done state tile tid=true \/ In (tile,tid) pending.
Proof.
  induction pending as [|[tile tid] pending IH];intros state Distinct Pending.
  - exists state;split;[constructor|intros;split;[left;assumption|intros [H|[]];exact H]].
  - inversion Distinct as [|? ? Absent Rest];subst.
    destruct (Pending (tile,tid) (or_introl eq_refl)) as [Tile [Tid Fresh]];cbn [fst snd] in Tile,Tid,Fresh.
    set (middle:={|gt_done:=gt_mark (gt_done state) tile tid;
      gt_log:=rev (gb_thread_outputs s t1 t2 r1 A B rows kact tile tid)++gt_log state|}).
    assert (Step:gb_machine_step s t1 t2 r1 A B rows kact (tile,tid) state middle) by (apply GbStep;assumption).
    assert (Marked:forall tile' tid',gt_done middle tile' tid'=true <-> (tile'=tile /\ tid'=tid) \/ gt_done state tile' tid'=true).
    { intros tile' tid';unfold middle;cbn [gt_done];unfold gt_mark.
      destruct (Nat.eqb_spec tile' tile);destruct (Nat.eqb_spec tid' tid);cbn [andb];subst;intuition congruence. }
    destruct (IH middle Rest) as [final [Run Final]].
    { intros [tile' tid'] M;destruct (Pending (tile',tid') (or_intror M)) as [T' [D' F']];cbn [fst snd] in *.
      split;[exact T'|split;[exact D'|]].
      destruct (gt_done middle tile' tid') eqn:E;[|reflexivity].
      apply Marked in E as [[-> ->]|E];[contradiction|congruence]. }
    exists final;split;[econstructor;[exact Step|exact Run]|].
    intros tile' tid';rewrite Final,Marked.
    split;[intros [[[-> ->]|D]|M];[right;left;reflexivity|left;exact D|right;right;exact M]|].
    intros [D|M];[left;right;exact D|];cbn [In] in M;destruct M as [E|M];[injection E as -> ->;left;left;split;reflexivity|right;exact M].
Qed.

Theorem gb_finished_run_exists : exists actions state,
  gb_run s t1 t2 r1 A B rows kact actions gt_initial state /\ gb_finished s t1 t2 r1 state.
Proof.
  destruct (gb_run_through gb_pairs gt_initial gb_pairs_nodup) as [final [Run Final]].
  { intros [tile tid] M;apply gb_pairs_member in M as [Tile Tid];repeat split;assumption. }
  exists gb_pairs,final;split;[exact Run|].
  intros tile tid Tile Tid;apply Final;right;apply gb_pairs_member;split;assumption.
Qed.

Theorem gb_finished_outputs_exact : forall actions state,
  gb_run s t1 t2 r1 A B rows kact actions gt_initial state ->
  gb_finished s t1 t2 r1 state -> gt_outputs_exact s A B rows kact state.
Proof.
  intros actions state Run Finished.
  destruct (gb_run_inv _ _ _ Run gb_initial_inv) as [done [Distinct [Valid [Done Log]]]].
  assert (All:Permutation done gb_pairs).
  { apply NoDup_Permutation;[exact Distinct|exact gb_pairs_nodup|].
    intros [tile tid];rewrite gb_pairs_member;split.
    - intros M;exact (Valid _ M).
    - intros [Tile Tid];apply Done,Finished;assumption. }
  assert (Perm:Permutation (gt_log state) gb_all).
  { eapply Permutation_trans;[exact Log|unfold gb_all].
    clear -All;induction All;cbn [flat_map];[apply Permutation_refl| | |].
    - apply Permutation_app_head;exact IHAll.
    - rewrite !app_assoc;apply Permutation_app_tail,Permutation_app_comm.
    - eapply Permutation_trans;eassumption. }
  assert (Keys:NoDup (map fst (gt_log state))).
  { apply (Permutation_NoDup (Permutation_map fst (Permutation_sym Perm)));exact gb_all_keys_distinct. }
  split;[exact Keys|split].
  - intros index word M;apply gb_all_active with word;exact (Permutation_in _ Perm M).
  - intros r c R C;apply gt_log_word_unique;[exact Keys|].
    exact (Permutation_in _ (Permutation_sym Perm) (gb_all_cover r c R C)).
Qed.
End Runs.

(** What an accepted schedule provides to the run theorems. *)
Lemma gb_validb_facts : forall s t1 t2 r1,gb_validb s t1 t2 r1=true ->
  gt_geometry (gb_top s t1 r1) t1 /\ gt_geometry (gb_bottom s t1 r1) t2 /\ gt_threads t1=gt_threads t2 /\
  gt_a_transposed (gt_operands s)=false /\ gt_a_batched (gt_operands s)=false /\ gt_batch_rows (gt_operands s)=0 /\
  gt_mask s=GtMaskNone /\ gb_split t1 r1<gt_rows_cap s.
Proof.
  intros s t1 t2 r1 Valid;unfold gb_validb in Valid;repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[[[[[[Pos V1] V2] Th] At] Ab] Rb] Mk].
  apply Nat.eqb_eq in Th,Rb;apply Bool.negb_true_iff in At,Ab.
  pose proof (gt_validb_geometry _ _ V2) as G2;pose proof (gt_validb_geometry _ _ V1) as G1.
  split;[exact G1|split;[exact G2|split;[exact Th|split;[exact At|split;[exact Ab|split;[exact Rb|split]]]]]].
  - destruct (gt_mask s);[reflexivity|discriminate|discriminate].
  - pose proof (gg_rows _ _ G2) as R2;pose proof (gg_bm0 _ _ G2) as B2;cbn [gb_bottom gt_rows_cap] in R2;lia.
Qed.

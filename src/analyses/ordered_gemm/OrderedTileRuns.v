(** Runs of the ordered tiled GEMM machine (#252): a finished run exists,
    every maximal run is finished, and a finished run publishes every active
    output exactly once with its declared chain and nothing else. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Arith.Arith Lia ZArith.ZArith Sorting.Permutation.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry OrderedTileValue.
Import ListNotations.
Open Scope nat_scope.

(** Distinct keys of a concatenation. *)
Lemma gt_nodup_flat_map : forall (X Y:Type) (key:Y->nat) (f:X->list Y) (l:list X),
  NoDup l -> (forall x,In x l -> NoDup (map key (f x))) ->
  (forall x x' y y',In x l -> In x' l -> In y (f x) -> In y' (f x') -> key y=key y' -> x=x') ->
  NoDup (map key (flat_map f l)).
Proof.
  intros X Y key f l;induction l as [|a l IH];intros Distinct Each Apart;cbn [flat_map];[constructor|].
  inversion Distinct as [|? ? Absent Rest];subst.
  rewrite map_app;apply NoDup_app.
  - apply Each;left;reflexivity.
  - apply IH;[exact Rest|intros x M;apply Each;right;exact M|].
    intros x x' y y' M M';apply Apart;right;assumption.
  - intros k Here There.
    apply in_map_iff in Here as [y [Ky Iny]];apply in_map_iff in There as [y' [Ky' Iny']].
    apply in_flat_map in Iny' as [x' [Mx' Iny'']].
    assert (Same:a=x') by (apply (Apart a x' y y');[left;reflexivity|right;exact Mx'|exact Iny|exact Iny''|congruence]).
    subst x';contradiction.
Qed.

Lemma gt_nodup_map_injective : forall (X Y:Type) (f:X->Y) l,(forall x y,f x=f y -> x=y) -> NoDup l -> NoDup (map f l).
Proof.
  intros X Y f l Inj;induction l as [|a l IH];intros Distinct;cbn [map];[constructor|].
  inversion Distinct as [|? ? Absent Rest];subst;constructor;[|exact (IH Rest)].
  intros M;apply in_map_iff in M as [x [E Mx]];apply Inj in E;subst;contradiction.
Qed.
Lemma gt_log_word_unique : forall log index word,NoDup (map fst log) -> In (index,word) log -> gt_log_word log index=Some word.
Proof.
  induction log as [|[k w] log IH];intros index word Distinct Member;[destruct Member|].
  cbn [map] in Distinct;inversion Distinct as [|? ? Absent Rest];subst.
  cbn [gt_log_word];destruct Member as [Here|There].
  - injection Here as <- <-;rewrite Nat.eqb_refl;reflexivity.
  - destruct (Nat.eqb_spec k index) as [<-|Other];[|exact (IH _ _ Rest There)].
    exfalso;apply Absent;apply in_map_iff;exists (k,word);split;[reflexivity|exact There].
Qed.

Section Runs.
Variable s:gt_shape.
Variable t:gt_tile.
Variables A B:nat->Z.
Variables rows kact:nat.
Hypothesis G:gt_geometry s t.
Hypothesis Rows:rows<=gt_rows_cap s.

Definition gt_outputs (p:nat*nat) := gt_thread_outputs s t A B rows kact (fst p) (snd p).
Definition gt_pairs := flat_map (fun tile=>map (fun tid=>(tile,tid)) (seq 0 (gt_threads t))) (seq 0 (gt_grid s t)).
Definition gt_all := flat_map gt_outputs gt_pairs.

Lemma gt_pairs_member : forall tile tid,In (tile,tid) gt_pairs <-> tile<gt_grid s t /\ tid<gt_threads t.
Proof.
  intros tile tid;unfold gt_pairs;rewrite in_flat_map;split.
  - intros [x [Mx My]];apply in_map_iff in My as [y [E Iy]];injection E as -> ->.
    apply in_seq in Mx,Iy;lia.
  - intros [Tile Tid];exists tile;split;[apply in_seq;lia|apply in_map_iff;exists tid;split;[reflexivity|apply in_seq;lia]].
Qed.
Lemma gt_pairs_nodup : NoDup gt_pairs.
Proof.
  unfold gt_pairs.
  assert (General:forall (l:list nat),NoDup l -> NoDup (flat_map (fun tile=>map (fun tid=>(tile,tid)) (seq 0 (gt_threads t))) l)).
  { induction l as [|a l IH];intros Distinct;cbn [flat_map];[constructor|].
    inversion Distinct as [|? ? Absent Rest];subst.
    apply NoDup_app.
    - apply gt_nodup_map_injective;[intros x y E;injection E as ->;reflexivity|apply seq_NoDup].
    - apply IH,Rest.
    - intros [x y] Here There;apply in_map_iff in Here as [z [E _]];injection E as -> ->.
      apply in_flat_map in There as [w [Mw Iw]];apply in_map_iff in Iw as [v [E' _]];injection E' as -> ->.
      contradiction. }
  apply General,seq_NoDup.
Qed.

(** Membership of one thread's publications. *)
Lemma gt_thread_outputs_member : forall tile tid index word,
  In (index,word) (gt_thread_outputs s t A B rows kact tile tid) <->
  exists i j,i<gt_tm t /\ j<gt_tn t /\
    let r:=gt_row_base s t tile+gt_local_row t tid i in let c:=gt_col_base s t tile+gt_local_col t tid j in
    gt_row0 s t tile<=r /\ r<rows /\ gt_col0 s t tile<=c /\ index=r*gt_columns s+c /\
    word=gt_published_word s t A B kact tile (gt_local_row t tid i) (gt_local_col t tid j) r c.
Proof.
  intros tile tid index word;unfold gt_thread_outputs;rewrite in_flat_map;split.
  - intros [i [Mi Inner]];apply in_flat_map in Inner as [j [Mj Hit]].
    apply in_seq in Mi,Mj.
    destruct (_ && _ && _) eqn:Cond;[|destruct Hit].
    destruct Hit as [E|[]];injection E as <- <-.
    repeat rewrite Bool.andb_true_iff in Cond;destruct Cond as [[R0 R1] C0].
    apply Nat.leb_le in R0,C0;apply Nat.ltb_lt in R1.
    exists i,j;cbv zeta;repeat split;try lia;reflexivity.
  - intros [i [j [Mi [Mj Rest]]]];cbv zeta in Rest;destruct Rest as [R0 [R1 [C0 [Index Word]]]].
    exists i;split;[apply in_seq;lia|];apply in_flat_map;exists j;split;[apply in_seq;lia|].
    apply Nat.leb_le in R0,C0;apply Nat.ltb_lt in R1;rewrite R0,R1,C0;cbn;left;subst;reflexivity.
Qed.

(** The rows and columns a publication names. *)
Lemma gt_published_coordinates : forall tile tid i j,tid<gt_threads t -> i<gt_tm t -> j<gt_tn t ->
  gt_row_base s t tile+gt_local_row t tid i<gt_row_base s t tile+gt_bm t /\
  gt_col_base s t tile+gt_local_col t tid j<gt_columns s /\
  gt_col_base s t tile+gt_local_col t tid j<gt_col_base s t tile+gt_bn t.
Proof.
  intros tile tid i j Tid I J.
  pose proof (gt_local_row_bound s t G tid i Tid I);pose proof (gt_local_col_bound s t G tid j Tid J).
  pose proof (gt_col_window s t G tile);lia.
Qed.

Lemma gt_index_parts : forall r c r' c',c<gt_columns s -> c'<gt_columns s ->
  r*gt_columns s+c=r'*gt_columns s+c' -> r=r' /\ c=c'.
Proof. intros r c r' c' C C' Same;exact (gt_rep _ _ _ _ _ C C' Same). Qed.

Theorem gt_all_keys_distinct : NoDup (map fst gt_all).
Proof.
  unfold gt_all;apply gt_nodup_flat_map;[exact gt_pairs_nodup| |].
  - intros [tile tid] Member;apply gt_pairs_member in Member as [Tile Tid].
    unfold gt_outputs,gt_thread_outputs;cbn [fst snd].
    apply gt_nodup_flat_map;[apply seq_NoDup| |].
    + intros i Mi;apply gt_nodup_flat_map;[apply seq_NoDup| |].
      * intros j _;destruct (_ && _ && _);cbn;[constructor;[intros []|constructor]|constructor].
      * intros j j' y y' Mj Mj' Hy Hy' Key.
        destruct (_ && _ && _) in Hy;[|destruct Hy];destruct Hy as [Ey|[]].
        destruct (_ && _ && _) in Hy';[|destruct Hy'];destruct Hy' as [Ey'|[]].
        subst y y';cbn [fst] in Key.
        apply in_seq in Mi,Mj,Mj'.
        destruct (gt_published_coordinates tile tid i j Tid ltac:(lia) ltac:(lia)) as [_ [Cj _]].
        destruct (gt_published_coordinates tile tid i j' Tid ltac:(lia) ltac:(lia)) as [_ [Cj' _]].
        destruct (gt_index_parts _ _ _ _ Cj Cj' Key) as [_ Col].
        assert (Lc:gt_local_col t tid j=gt_local_col t tid j') by lia.
        exact (proj2 (proj2 (gt_local_injective s t G tid tid i i j j' Tid Tid ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
          eq_refl Lc))).
    + intros i i' y y' Mi Mi' Hy Hy' Key.
      apply in_flat_map in Hy as [j [Mj Hy]];apply in_flat_map in Hy' as [j' [Mj' Hy']].
      destruct (_ && _ && _) in Hy;[|destruct Hy];destruct Hy as [Ey|[]].
      destruct (_ && _ && _) in Hy';[|destruct Hy'];destruct Hy' as [Ey'|[]].
      subst y y';cbn [fst] in Key.
      apply in_seq in Mi,Mi',Mj,Mj'.
      destruct (gt_published_coordinates tile tid i j Tid ltac:(lia) ltac:(lia)) as [_ [Cj _]].
      destruct (gt_published_coordinates tile tid i' j' Tid ltac:(lia) ltac:(lia)) as [_ [Cj' _]].
      destruct (gt_index_parts _ _ _ _ Cj Cj' Key) as [Row Col].
      assert (Lr:gt_local_row t tid i=gt_local_row t tid i') by lia.
      assert (Lc:gt_local_col t tid j=gt_local_col t tid j') by lia.
      exact (proj1 (proj2 (gt_local_injective s t G tid tid i i' j j' Tid Tid ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Lr Lc))).
  - intros [tile tid] [tile' tid'] [index word] [index' word'] M M' Hy Hy' Key;cbn [fst] in Key;subst index'.
    apply gt_pairs_member in M as [Tile Tid];apply gt_pairs_member in M' as [Tile' Tid'].
    unfold gt_outputs in Hy,Hy';cbn [fst snd] in Hy,Hy'.
    apply gt_thread_outputs_member in Hy as [i [j [I [J Hy]]]];apply gt_thread_outputs_member in Hy' as [i' [j' [I' [J' Hy']]]].
    cbv zeta in Hy,Hy';destruct Hy as [R0 [R1 [C0 [Index _]]]];destruct Hy' as [R0' [R1' [C0' [Index' _]]]].
    destruct (gt_published_coordinates tile tid i j Tid I J) as [Rb [Cb Cw]].
    destruct (gt_published_coordinates tile' tid' i' j' Tid' I' J') as [Rb' [Cb' Cw']].
    rewrite Index in Index';destruct (gt_index_parts _ _ _ _ Cb Cb' Index') as [Row Col].
    destruct (gt_owned_tile s t G tile _ _ R0 Rb C0 Cw) as [Tr Tc].
    destruct (gt_owned_tile s t G tile' _ _ R0' Rb' C0' Cw') as [Tr' Tc'].
    assert (SameTile:tile=tile') by (apply (gt_tile_parts_unique s t tile tile' Tile Tile');congruence).
    subst tile'.
    assert (Lr:gt_local_row t tid i=gt_local_row t tid' i') by lia.
    assert (Lc:gt_local_col t tid j=gt_local_col t tid' j') by lia.
    destruct (gt_local_injective s t G tid tid' i i' j j' Tid Tid' I I' J J' Lr Lc) as [<- _];reflexivity.
Qed.

Theorem gt_all_active : forall index word,In (index,word) gt_all -> index<rows*gt_columns s.
Proof.
  intros index word Member;unfold gt_all in Member;apply in_flat_map in Member as [[tile tid] [M Hy]].
  apply gt_pairs_member in M as [Tile Tid];unfold gt_outputs in Hy;cbn [fst snd] in Hy.
  apply gt_thread_outputs_member in Hy as [i [j [I [J Hy]]]];cbv zeta in Hy;destruct Hy as [_ [R1 [_ [Index _]]]].
  destruct (gt_published_coordinates tile tid i j Tid I J) as [_ [Cb _]].
  subst index;nia.
Qed.

Theorem gt_all_cover : forall r c,r<rows -> c<gt_columns s -> In (r*gt_columns s+c,gt_output s A B kact r c) gt_all.
Proof.
  intros r c R C.
  set (tile:=gt_output_tile s t r c).
  destruct (gt_output_tile_parts s t G r c C) as [Tr Tc];fold tile in Tr,Tc.
  pose proof (gt_output_tile_grid s t G r c ltac:(lia) C) as Tile;fold tile in Tile.
  pose proof (gt_row_window s t G tile) as [Rw0 Rw1];pose proof (gt_col_window s t G tile) as [Cw0 Cw1].
  pose proof (gg_bm0 _ _ G);pose proof (gg_bn0 _ _ G).
  destruct (gt_output_tile_window s t G r c ltac:(lia) C) as (Row0&RowB&Col0&ColB&RowTop&ColTop);fold tile in Row0,RowB,Col0,ColB,RowTop,ColTop.
  assert (Rho:r-gt_row_base s t tile<gt_bm t) by lia.
  assert (Gam:c-gt_col_base s t tile<gt_bn t) by lia.
  destruct (gt_local_cover s t G _ _ Rho Gam) as [tid [i [j [Tid [I [J [Lr Lc]]]]]]].
  unfold gt_all;apply in_flat_map;exists (tile,tid);split;[apply gt_pairs_member;split;assumption|].
  unfold gt_outputs;cbn [fst snd];apply gt_thread_outputs_member.
  exists i,j;split;[exact I|split;[exact J|]];cbv zeta;rewrite Lr,Lc.
  replace (gt_row_base s t tile+(r-gt_row_base s t tile)) with r by lia.
  replace (gt_col_base s t tile+(c-gt_col_base s t tile)) with c by lia.
  repeat split;try assumption.
  unfold gt_published_word,gt_output.
  rewrite (gt_tile_value_chain s t A B kact tile _ _ (gg_bk _ _ G) (fun k c=>gt_row_base_batch s t G tile _ k c Rho)).
  replace (gt_row_base s t tile+(r-gt_row_base s t tile)) with r by lia.
  replace (gt_col_base s t tile+(c-gt_col_base s t tile)) with c by lia.
  (* a zero tile owns only outputs the mask discards (#425) *)
  destruct (gt_zero_tileb s t tile) eqn:Zero.
  - unfold gt_zero_tileb in Zero;destruct (gt_mask s);[discriminate| |];apply Nat.leb_le in Zero;cbn [gt_keepb].
    + destruct (Nat.leb_spec r c);[lia|reflexivity].
    + destruct (Nat.leb_spec c r);[lia|reflexivity].
  - destruct (gt_keepb (gt_mask s) r c);reflexivity.
Qed.

(** ** Reachable states *)
Definition gt_inv (state:gt_state) := exists done,NoDup done /\
  (forall p,In p done -> fst p<gt_grid s t /\ snd p<gt_threads t) /\
  (forall tile tid,gt_done state tile tid=true <-> In (tile,tid) done) /\
  Permutation (gt_log state) (flat_map gt_outputs done).

Lemma gt_initial_inv : gt_inv gt_initial.
Proof.
  exists [];split;[constructor|split;[intros p []|split;[intros tile tid;cbn;split;[discriminate|intros []]|constructor]]].
Qed.
Lemma gt_step_inv : forall action state next,
  gt_machine_step s t A B rows kact action state next -> gt_inv state -> gt_inv next.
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
  - cbn [gt_log flat_map];unfold gt_outputs at 1;cbn [fst snd].
    apply Permutation_app;[apply Permutation_sym,Permutation_rev|exact Log].
Qed.
Lemma gt_run_inv : forall actions state final,gt_run s t A B rows kact actions state final -> gt_inv state -> gt_inv final.
Proof.
  intros actions state final Run;induction Run as [|action actions state middle final Step Run IH];[tauto|].
  intros Inv;apply IH,(gt_step_inv _ _ _ Step Inv).
Qed.

Theorem gt_maximal_finished : forall state,
  (forall action next,~gt_machine_step s t A B rows kact action state next) -> gt_finished s t state.
Proof.
  intros state Maximal tile tid Tile Tid.
  destruct (gt_done state tile tid) eqn:Done;[reflexivity|].
  exfalso;apply (Maximal (tile,tid) _ (GtStep s t A B rows kact tile tid state Tile Tid Done)).
Qed.

Lemma gt_run_through : forall pending state,NoDup pending ->
  (forall p,In p pending -> fst p<gt_grid s t /\ snd p<gt_threads t /\ gt_done state (fst p) (snd p)=false) ->
  exists final,gt_run s t A B rows kact pending state final /\
    forall tile tid,gt_done final tile tid=true <-> gt_done state tile tid=true \/ In (tile,tid) pending.
Proof.
  induction pending as [|[tile tid] pending IH];intros state Distinct Pending.
  - exists state;split;[constructor|intros;split;[left;assumption|intros [H|[]];exact H]].
  - inversion Distinct as [|? ? Absent Rest];subst.
    destruct (Pending (tile,tid) (or_introl eq_refl)) as [Tile [Tid Fresh]];cbn [fst snd] in Tile,Tid,Fresh.
    set (middle:={|gt_done:=gt_mark (gt_done state) tile tid;
      gt_log:=rev (gt_thread_outputs s t A B rows kact tile tid)++gt_log state|}).
    assert (Step:gt_machine_step s t A B rows kact (tile,tid) state middle) by (apply GtStep;assumption).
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

Theorem gt_finished_run_exists : exists actions state,gt_run s t A B rows kact actions gt_initial state /\ gt_finished s t state.
Proof.
  destruct (gt_run_through gt_pairs gt_initial gt_pairs_nodup) as [final [Run Final]].
  { intros [tile tid] M;apply gt_pairs_member in M as [Tile Tid];repeat split;assumption. }
  exists gt_pairs,final;split;[exact Run|].
  intros tile tid Tile Tid;apply Final;right;apply gt_pairs_member;split;assumption.
Qed.

Theorem gt_finished_outputs_exact : forall actions state,gt_run s t A B rows kact actions gt_initial state ->
  gt_finished s t state -> gt_outputs_exact s A B rows kact state.
Proof.
  intros actions state Run Finished.
  destruct (gt_run_inv _ _ _ Run gt_initial_inv) as [done [Distinct [Valid [Done Log]]]].
  assert (All:Permutation done gt_pairs).
  { apply NoDup_Permutation;[exact Distinct|exact gt_pairs_nodup|].
    intros [tile tid];rewrite gt_pairs_member;split.
    - intros M;exact (Valid _ M).
    - intros [Tile Tid];apply Done,Finished;assumption. }
  assert (Perm:Permutation (gt_log state) gt_all).
  { eapply Permutation_trans;[exact Log|unfold gt_all].
    (* only the empty case is closed by reflexivity: a failed attempt on the
       others would compare published words structurally (#433) *)
    clear -All;induction All;cbn [flat_map];[apply Permutation_refl| | |].
    - apply Permutation_app_head;exact IHAll.
    - rewrite !app_assoc;apply Permutation_app_tail,Permutation_app_comm.
    - eapply Permutation_trans;eassumption. }
  assert (Keys:NoDup (map fst (gt_log state))).
  { apply (Permutation_NoDup (Permutation_map fst (Permutation_sym Perm)));exact gt_all_keys_distinct. }
  split;[exact Keys|split].
  - intros index word M;apply gt_all_active with word;exact (Permutation_in _ Perm M).
  - intros r c R C;apply gt_log_word_unique;[exact Keys|].
    exact (Permutation_in _ (Permutation_sym Perm) (gt_all_cover r c R C)).
Qed.
End Runs.

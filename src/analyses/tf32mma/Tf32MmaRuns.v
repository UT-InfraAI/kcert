(** Runs of the native TF32 machine. Every reachable state publishes each
    output at most once, with a value its warp may publish; a finished state
    publishes every active output; under the device premise and the progress
    premise every maximal run is finished and a finished run exists. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaChain Tf32MmaOutput.
Import ListNotations.
Open Scope nat_scope.

Lemma tc_finite_choice_row : forall (P:nat->Z->Prop) m,
  (forall k,k<m -> exists v,P k v) -> exists V,forall k,k<m -> P k (V k).
Proof.
  intros P m;induction m;intros H;[exists (fun _=>0%Z);intros;lia|].
  destruct IHm as [V HV];[intros;apply H;lia|].
  destruct (H m ltac:(lia)) as [v Hv].
  exists (fun k=>if Nat.eqb k m then v else V k);intros k K.
  destruct (Nat.eqb_spec k m);[subst;exact Hv|apply HV;lia].
Qed.
Lemma tc_finite_choice : forall (P:nat->nat->Z->Prop) n m,
  (forall i k,i<n -> k<m -> exists v,P i k v) -> exists V,forall i k,i<n -> k<m -> P i k (V i k).
Proof.
  intros P n m;induction n;intros H;[exists (fun _ _=>0%Z);intros;lia|].
  destruct IHn as [V HV];[intros;apply H;lia|].
  destruct (tc_finite_choice_row (P n) m (fun k K=>H n k ltac:(lia) K)) as [Vn HVn].
  exists (fun i k=>if Nat.eqb i n then Vn k else V i k);intros i k I K.
  destruct (Nat.eqb_spec i n);[subst;apply HVn,K|apply HV;lia].
Qed.

Lemma tc_all_or_open : forall (P:nat->nat->Prop) n m,(forall i k,{P i k}+{~P i k}) ->
  (forall i k,i<n -> k<m -> P i k) \/ (exists i k,i<n /\ k<m /\ ~P i k).
Proof.
  intros P n m Dec;induction n.
  - left;intros;lia.
  - destruct IHn as [All|[i [k [I [K Open]]]]];[|right;exists i,k;repeat split;[lia|exact K|exact Open]].
    assert (Row:(forall k,k<m -> P n k) \/ (exists k,k<m /\ ~P n k)).
    { clear All;induction m;[left;intros;lia|].
      destruct IHm as [AllR|[k [K Open]]];[|right;exists k;split;[lia|exact Open]].
      destruct (Dec n m) as [Yes|No];[left;intros k K;destruct (Nat.eq_dec k m);[subst;exact Yes|apply AllR;lia]|].
      right;exists m;split;[lia|exact No]. }
    destruct Row as [AllR|[k [K Open]]].
    + left;intros i k I K;destruct (Nat.eq_dec i n);[subst;apply AllR,K|apply All;lia].
    + right;exists n,k;repeat split;[lia|exact K|exact Open].
Qed.

Section Runs.
Variable native:mma_tf32_dot->Z->Prop.
Variable s:tc_shape.
Variables rows grid:nat.
Variables w x:nat->Z.
Hypothesis ShapeValid:tc_shape_validb s=true.
Hypothesis GridPositive:0<grid.
Let Shape:=tc_shape_validb_facts s ShapeValid.
Let OC:=tc_out_channels s.
Let NT:=tc_tile s.
Let LOUT:=tc_out_length s.
Let TPR:=tc_tiles_per_row s.

Lemma tc_lout_positive : 0<LOUT.
Proof. unfold LOUT,tc_out_length;pose proof (tcs_length _ Shape);lia. Qed.
Lemma tc_tpr_positive : 0<TPR.
Proof.
  unfold TPR,tc_tiles_per_row;pose proof tc_lout_positive;pose proof (tcs_tile _ Shape).
  fold LOUT;apply Nat.div_str_pos;unfold NT in *;lia.
Qed.

(** Coordinates of an output index. *)
Definition tc_out_row idx := idx/LOUT.
Definition tc_out_col idx := idx mod LOUT.
Definition tc_out_tile idx := (tc_out_row idx/OC)*TPR+tc_out_col idx/NT.
Definition tc_out_warp idx := (tc_out_row idx mod OC)/16.
Definition tc_out_trow idx := (tc_out_row idx mod OC) mod 16.
Definition tc_out_pos idx := tc_out_col idx mod NT.
Definition tc_out_block idx := tc_out_tile idx mod grid.
Definition tc_out_count idx := tc_out_tile idx/grid.

Lemma tc_warp_outputs_member : forall tile wp V idx v,
  In (idx,v) (tc_warp_outputs s rows tile wp V) ->
  exists row p,row<16 /\ p<NT /\ tc_tile_batch s tile*OC+16*wp+row<rows /\ tc_tile_start s tile+p<LOUT /\
  idx=tc_output_index s (tc_tile_batch s tile*OC+16*wp+row) (tc_tile_start s tile+p) /\ v=V row p.
Proof.
  intros tile wp V idx v Member;unfold tc_warp_outputs in Member.
  apply in_flat_map in Member as [row [Row Member]];apply in_seq in Row.
  apply in_flat_map in Member as [p [P Member]];apply in_seq in P.
  destruct (Nat.ltb _ rows && Nat.ltb _ (tc_out_length s)) eqn:Active;[|contradiction].
  apply Bool.andb_true_iff in Active as [Ar Aj];apply Nat.ltb_lt in Ar,Aj.
  destruct Member as [Same|[]];injection Same as <- <-.
  exists row,p;repeat split;try lia;reflexivity.
Qed.
Lemma tc_warp_outputs_coordinates : forall tile wp V idx v,
  wp<tc_warps s -> tile<tc_tiles s rows -> In (idx,v) (tc_warp_outputs s rows tile wp V) ->
  idx<rows*LOUT /\ tc_out_tile idx=tile /\ tc_out_warp idx=wp /\ v=V (tc_out_trow idx) (tc_out_pos idx).
Proof.
  intros tile wp V idx v Warp Tile Member.
  destruct (tc_warp_outputs_member tile wp V idx v Member) as [row [p [Row [P [Ar [Aj [Idx Val]]]]]]].
  pose proof (tcs_oc16 _ Shape) as O16;pose proof tc_tpr_positive as Tp;pose proof (tcs_tile _ Shape) as Tl.
  set (b:=tc_tile_batch s tile) in *;set (n0:=tc_tile_start s tile) in *.
  set (r:=b*OC+16*wp+row) in *.
  assert (R:tc_out_row idx=r) by (unfold tc_out_row;rewrite Idx;unfold tc_output_index;apply (tc_div_eq _ _ r (n0+p));lia).
  assert (C:tc_out_col idx=n0+p) by (unfold tc_out_col;rewrite Idx;unfold tc_output_index;apply (tc_mod_eq _ _ r (n0+p));lia).
  assert (Hoc:16*wp+row<OC) by (unfold OC in *;lia).
  assert (RB:r/OC=b) by (apply (tc_div_eq _ _ b (16*wp+row));unfold r;lia).
  assert (RM:r mod OC=16*wp+row) by (apply (tc_mod_eq _ _ b (16*wp+row));unfold r;lia).
  assert (Start:n0=(tile mod TPR)*NT) by reflexivity.
  assert (TM:tile mod TPR<TPR) by (apply Nat.mod_upper_bound;lia).
  assert (CD:(n0+p)/NT=tile mod TPR) by (apply (tc_div_eq _ _ (tile mod TPR) p);unfold NT in *;lia).
  assert (CM:(n0+p) mod NT=p) by (apply (tc_mod_eq _ _ (tile mod TPR) p);unfold NT in *;lia).
  assert (Tile':b*TPR+tile mod TPR=tile).
  { unfold b,tc_tile_batch;fold TPR;pose proof (Nat.div_mod tile TPR ltac:(lia));lia. }
  split;[rewrite Idx;unfold tc_output_index;fold LOUT;nia|].
  split;[unfold tc_out_tile;rewrite R,C,RB,CD;exact Tile'|].
  split;[unfold tc_out_warp;rewrite R,RM;apply (tc_div_eq _ _ wp row);lia|].
  rewrite Val;unfold tc_out_trow,tc_out_pos;rewrite R,C,RM,CM.
  f_equal;symmetry;apply (tc_mod_eq _ _ wp row);lia.
Qed.
Lemma tc_warp_outputs_nodup : forall tile wp V,NoDup (map fst (tc_warp_outputs s rows tile wp V)).
Proof.
  intros tile wp V.
  assert (Inj:forall idx v v',In (idx,v) (tc_warp_outputs s rows tile wp V) -> In (idx,v') (tc_warp_outputs s rows tile wp V) -> True)
    by (intros;exact I).
  unfold tc_warp_outputs.
  set (b:=tc_tile_batch s tile);set (n0:=tc_tile_start s tile).
  set (inner:=fun row=>flat_map (fun p=>
    if Nat.ltb (b*tc_out_channels s+16*wp+row) rows && Nat.ltb (n0+p) (tc_out_length s)
    then [(tc_output_index s (b*tc_out_channels s+16*wp+row) (n0+p),V row p)] else []) (seq 0 (tc_tile s))).
  assert (Key:forall row row' p p',row<16 -> row'<16 -> n0+p<LOUT -> n0+p'<LOUT ->
    tc_output_index s (b*OC+16*wp+row) (n0+p)=tc_output_index s (b*OC+16*wp+row') (n0+p') -> row=row' /\ p=p').
  { intros row row' p p' R R' P P' Same;unfold tc_output_index in Same;fold LOUT in Same.
    assert (D:=f_equal (fun i=>i/LOUT) Same);assert (M:=f_equal (fun i=>i mod LOUT) Same);cbn beta in D,M.
    rewrite (tc_div_eq _ _ (b*OC+16*wp+row) (n0+p)),(tc_div_eq _ _ (b*OC+16*wp+row') (n0+p')) in D by lia.
    rewrite (tc_mod_eq _ _ (b*OC+16*wp+row) (n0+p)),(tc_mod_eq _ _ (b*OC+16*wp+row') (n0+p')) in M by lia.
    split;lia. }
  (* Indices are pairwise distinct: a generic list argument over the two nested loops. *)
  assert (Gen:forall rowsl,NoDup rowsl -> (forall row,In row rowsl -> row<16) ->
    NoDup (map fst (flat_map inner rowsl))).
  { induction rowsl as [|row others IH];intros Nd Bound;[constructor|].
    inversion Nd as [|? ? NotIn Nd'];subst.
    cbn [flat_map];rewrite map_app;apply NoDup_app.
    - unfold inner.
      assert (Inner:forall ps,NoDup ps -> NoDup (map fst (flat_map (fun p=>
        if Nat.ltb (b*tc_out_channels s+16*wp+row) rows && Nat.ltb (n0+p) (tc_out_length s)
        then [(tc_output_index s (b*tc_out_channels s+16*wp+row) (n0+p),V row p)] else []) ps))).
      { induction ps as [|p ps IHp];intros Ndp;[constructor|].
        inversion Ndp as [|? ? NotInP Ndp'];subst;cbn [flat_map];rewrite map_app.
        destruct (Nat.ltb _ rows && Nat.ltb (n0+p) _) eqn:A;cbn [map app];[|apply IHp,Ndp'].
        constructor;[|apply IHp,Ndp'].
        intros Member;apply in_map_iff in Member as [[idx v] [E Member]];cbn in E;subst idx.
        apply in_flat_map in Member as [p' [P' Member]].
        destruct (Nat.ltb _ rows && Nat.ltb (n0+p') _) eqn:A';[|contradiction].
        destruct Member as [Same|[]];injection Same as Same _.
        apply Bool.andb_true_iff in A as [_ Aj];apply Bool.andb_true_iff in A' as [_ Aj'];apply Nat.ltb_lt in Aj,Aj'.
        destruct (Key row row p' p ltac:(apply Bound;left;reflexivity) ltac:(apply Bound;left;reflexivity) Aj' Aj ltac:(first [exact Same|exact (eq_sym Same)]))
          as [_ Same'];subst p';contradiction. }
      apply Inner,seq_NoDup.
    - apply IH;[exact Nd'|intros;apply Bound;right;assumption].
    - intros idx Here There.
      apply in_map_iff in Here as [[i v] [E Here]];cbn in E;subst i.
      apply in_map_iff in There as [[i v'] [E There]];cbn in E;subst i.
      unfold inner in Here;apply in_flat_map in Here as [p [P Here]].
      destruct (Nat.ltb _ rows && Nat.ltb (n0+p) _) eqn:A;[|contradiction].
      destruct Here as [Same|[]];injection Same as Same _.
      apply in_flat_map in There as [row' [R' There]];unfold inner in There.
      apply in_flat_map in There as [p' [P' There]].
      destruct (Nat.ltb _ rows && Nat.ltb (n0+p') _) eqn:A';[|contradiction].
      destruct There as [Same'|[]];injection Same' as Same' _.
      apply Bool.andb_true_iff in A as [_ Aj];apply Bool.andb_true_iff in A' as [_ Aj'];apply Nat.ltb_lt in Aj,Aj'.
      rewrite <-Same' in Same.
      destruct (Key row' row p' p ltac:(apply Bound;right;exact R') ltac:(apply Bound;left;reflexivity) Aj' Aj ltac:(first [exact Same|exact (eq_sym Same)])) as [E _].
      subst row';contradiction. }
  apply Gen;[apply seq_NoDup|intros row R;apply in_seq in R;lia].
Qed.
Lemma tc_warp_outputs_complete : forall idx V,idx<rows*LOUT ->
  tc_out_tile idx<tc_tiles s rows /\ tc_out_warp idx<tc_warps s /\
  In (idx,V (tc_out_trow idx) (tc_out_pos idx)) (tc_warp_outputs s rows (tc_out_tile idx) (tc_out_warp idx) V).
Proof.
  intros idx V Bound.
  pose proof (tcs_oc16 _ Shape) as O16;pose proof (tcs_warps _ Shape) as Wp;pose proof tc_tpr_positive as Tp;
    pose proof (tcs_tile _ Shape) as Tl;pose proof tc_lout_positive as Lp.
  set (r:=tc_out_row idx);set (j:=tc_out_col idx).
  assert (Idx:idx=r*LOUT+j) by (unfold r,j,tc_out_row,tc_out_col;pose proof (Nat.div_mod idx LOUT ltac:(lia));lia).
  assert (Jl:j<LOUT) by (unfold j,tc_out_col;apply Nat.mod_upper_bound;lia).
  assert (Rl:r<rows) by (unfold r,tc_out_row;apply Nat.Div0.div_lt_upper_bound;lia).
  set (b:=r/OC);set (oc:=r mod OC).
  assert (Ocl:oc<OC) by (unfold oc;apply Nat.mod_upper_bound;unfold OC in *;lia).
  assert (Rd:r=b*OC+oc) by (unfold b,oc;pose proof (Nat.div_mod r OC ltac:(unfold OC in *;lia));lia).
  set (wp:=oc/16);set (row:=oc mod 16).
  assert (Od:oc=16*wp+row) by (unfold wp,row;pose proof (Nat.div_mod oc 16 ltac:(lia));lia).
  assert (Rowl:row<16) by (unfold row;apply Nat.mod_upper_bound;lia).
  assert (Wpl:wp<tc_warps s) by (unfold wp;apply Nat.Div0.div_lt_upper_bound;unfold OC in *;lia).
  set (jt:=j/NT);set (p:=j mod NT).
  assert (Jd:j=jt*NT+p) by (unfold jt,p;pose proof (Nat.div_mod j NT ltac:(unfold NT in *;lia));lia).
  assert (Pl:p<NT) by (unfold p;apply Nat.mod_upper_bound;unfold NT in *;lia).
  assert (Jtl:jt<TPR).
  { unfold jt,TPR,tc_tiles_per_row;fold LOUT NT;apply Nat.Div0.div_lt_upper_bound.
    assert (LOUT<=NT*((LOUT+NT-1)/NT)).
    { pose proof (Nat.div_mod (LOUT+NT-1) NT ltac:(unfold NT in *;lia)).
      pose proof (Nat.mod_upper_bound (LOUT+NT-1) NT ltac:(unfold NT in *;lia));lia. }
    unfold NT in *;nia. }
  assert (Tile:tc_out_tile idx=b*TPR+jt) by reflexivity.
  assert (Bl:b<tc_active_batches s rows).
  { unfold tc_active_batches;fold OC;apply (Nat.lt_le_trans _ ((r+OC)/OC));
      [rewrite (tc_div_eq (r+OC) OC (b+1) oc) by lia;lia|apply Nat.Div0.div_le_mono;lia]. }
  split;[rewrite Tile;unfold tc_tiles;fold TPR;nia|].
  split;[exact Wpl|].
  assert (TB:tc_tile_batch s (b*TPR+jt)=b) by (unfold tc_tile_batch;fold TPR;apply (tc_div_eq _ _ b jt);lia).
  assert (TS:tc_tile_start s (b*TPR+jt)=jt*NT) by (unfold tc_tile_start;fold TPR;rewrite (tc_mod_eq _ _ b jt) by lia;reflexivity).
  rewrite Tile;change (tc_out_warp idx) with wp;unfold tc_warp_outputs;rewrite TB,TS.
  apply in_flat_map;exists row;split;[apply in_seq;lia|].
  apply in_flat_map;exists p;split;[apply in_seq;unfold NT in *;lia|].
  fold OC LOUT.
  replace (b*OC+16*wp+row) with r by lia;replace (jt*NT+p) with j by lia.
  apply Nat.ltb_lt in Rl as Rl';apply Nat.ltb_lt in Jl as Jl';rewrite Rl',Jl';cbn [andb].
  left;apply f_equal2;[unfold tc_output_index;fold LOUT;lia|reflexivity].
Qed.

(** ** Reachable states *)
Record tc_run_inv (state:tc_state) : Prop := {
  tci_outside:forall bid wp,~(bid<grid /\ wp<tc_warps s) -> tc_progress state bid wp=0;
  tci_bound:forall bid wp,bid<grid -> wp<tc_warps s -> tc_progress state bid wp<=tc_block_count s rows grid bid;
  tci_nodup:NoDup (map fst (tc_log state));
  tci_sound:forall idx v,In (idx,v) (tc_log state) -> idx<rows*LOUT /\
    tc_out_count idx<tc_progress state (tc_out_block idx) (tc_out_warp idx) /\
    exists V,tc_warp_values native s rows w x (tc_out_tile idx) (tc_out_warp idx) V /\ v=V (tc_out_trow idx) (tc_out_pos idx);
  tci_complete:forall idx,idx<rows*LOUT -> tc_out_count idx<tc_progress state (tc_out_block idx) (tc_out_warp idx) ->
    exists v,In (idx,v) (tc_log state)}.
Lemma tc_initial_inv : tc_run_inv tc_initial.
Proof. constructor;cbn;intros;try lia;try constructor;try contradiction. Qed.

Lemma tc_block_tile_block : forall bid c,bid<grid -> (tc_block_tile grid bid c) mod grid=bid /\ (tc_block_tile grid bid c)/grid=c.
Proof. intros bid c B;unfold tc_block_tile;split;[apply (tc_mod_eq _ _ c bid)|apply (tc_div_eq _ _ c bid)];lia. Qed.
Lemma tc_block_count_bound : forall bid c,bid<grid -> tc_block_tile grid bid c<tc_tiles s rows -> c<tc_block_count s rows grid bid.
Proof.
  intros bid c B T;unfold tc_block_count,tc_block_tile in *.
  destruct (Nat.ltb_spec bid (tc_tiles s rows));[|lia].
  apply (Nat.lt_le_trans _ ((c*grid+grid)/grid));[rewrite (Nat.div_add_l c grid grid) by lia;rewrite Nat.div_same by lia;lia|].
  apply Nat.Div0.div_le_mono;lia.
Qed.
Lemma tc_out_block_bound : forall idx,tc_out_block idx<grid.
Proof. intros;apply Nat.mod_upper_bound;lia. Qed.
Lemma tc_out_tile_decomposition : forall idx,tc_block_tile grid (tc_out_block idx) (tc_out_count idx)=tc_out_tile idx.
Proof. intros;unfold tc_block_tile,tc_out_block,tc_out_count;pose proof (Nat.div_mod (tc_out_tile idx) grid ltac:(lia));lia. Qed.

Theorem tc_step_inv : forall action state next,tc_run_inv state ->
  tc_step native s rows grid w x action state next -> tc_run_inv next.
Proof.
  intros action state next Inv Step;destruct Step as [bid wp state V B Wp tile Tile Values].
  set (c:=tc_progress state bid wp) in *.
  destruct (tc_block_tile_block bid c B) as [TB TC];fold tile in TB,TC.
  assert (CB:c<tc_block_count s rows grid bid) by (apply tc_block_count_bound;assumption).
  set (fresh:=tc_warp_outputs s rows tile wp V).
  assert (Prog:forall bid' wp',tc_set_progress (tc_progress state) bid wp (S c) bid' wp'=
    if Nat.eqb bid' bid && Nat.eqb wp' wp then S c else tc_progress state bid' wp') by reflexivity.
  constructor;cbn [tc_progress tc_log].
  - intros bid' wp' Out;rewrite Prog.
    destruct (Nat.eqb_spec bid' bid) as [E1|N1],(Nat.eqb_spec wp' wp) as [E2|N2];cbn [andb];
      [exfalso;apply Out;rewrite E1,E2;split;assumption| | |];
      apply (tci_outside _ Inv);assumption.
  - intros bid' wp' B' W';rewrite Prog.
    destruct (Nat.eqb_spec bid' bid) as [E1|N1],(Nat.eqb_spec wp' wp) as [E2|N2];cbn [andb];
      [rewrite E1;lia| | |];apply (tci_bound _ Inv);assumption.
  - rewrite map_app,map_rev;apply NoDup_app.
    + apply NoDup_rev,tc_warp_outputs_nodup.
    + apply (tci_nodup _ Inv).
    + intros idx Fresh Old.
      apply in_rev in Fresh;apply in_map_iff in Fresh as [[i v] [E Fresh]];cbn in E;subst i.
      apply in_map_iff in Old as [[i v'] [E Old]];cbn in E;subst i.
      destruct (tc_warp_outputs_coordinates tile wp V idx v Wp Tile Fresh) as [_ [OT [OW _]]].
      destruct (tci_sound _ Inv idx v' Old) as [_ [Count _]].
      unfold tc_out_block,tc_out_count in Count;rewrite OT,OW,TB,TC in Count;lia.
  - intros idx v Member;apply in_app_or in Member as [Fresh|Old].
    + apply in_rev in Fresh.
      destruct (tc_warp_outputs_coordinates tile wp V idx v Wp Tile Fresh) as [Bound [OT [OW Val]]].
      split;[exact Bound|split].
      * rewrite Prog;unfold tc_out_block,tc_out_count;rewrite OT,OW,TB,TC,!Nat.eqb_refl;cbn;lia.
      * exists V;rewrite OT,OW;split;[exact Values|exact Val].
    + destruct (tci_sound _ Inv idx v Old) as [Bound [Count Rel]];split;[exact Bound|split;[|exact Rel]].
      rewrite Prog;destruct (Nat.eqb (tc_out_block idx) bid && Nat.eqb (tc_out_warp idx) wp) eqn:E;[|exact Count].
      apply Bool.andb_true_iff in E as [E1 E2];apply Nat.eqb_eq in E1,E2;rewrite E1,E2 in Count;fold c in Count;lia.
  - intros idx Bound Count;rewrite Prog in Count.
    destruct (Nat.eqb (tc_out_block idx) bid && Nat.eqb (tc_out_warp idx) wp) eqn:E.
    + apply Bool.andb_true_iff in E as [E1 E2];apply Nat.eqb_eq in E1,E2.
      destruct (Nat.eq_dec (tc_out_count idx) c) as [Same|Other].
      * destruct (tc_warp_outputs_complete idx V Bound) as [_ [_ Member]].
        assert (OT:tc_out_tile idx=tile).
        { rewrite <-tc_out_tile_decomposition,E1,Same;reflexivity. }
        rewrite OT,E2 in Member;exists (V (tc_out_trow idx) (tc_out_pos idx));apply in_or_app;left;apply (proj1 (in_rev _ _)),Member.
      * destruct (tci_complete _ Inv idx Bound) as [v Old];[rewrite E1,E2;fold c;lia|].
        exists v;apply in_or_app;right;exact Old.
    + destruct (tci_complete _ Inv idx Bound Count) as [v Old];exists v;apply in_or_app;right;exact Old.
Qed.
Theorem tc_run_inv_preserved : forall actions state final,tc_run_inv state ->
  tc_run native s rows grid w x actions state final -> tc_run_inv final.
Proof. intros actions state final Inv Run;induction Run;[exact Inv|apply IHRun;eapply tc_step_inv;eassumption]. Qed.

(** A finished state publishes every active output exactly once. *)
Theorem tc_finished_permutation : forall state,tc_run_inv state -> tc_finished s rows grid state ->
  Permutation (map fst (tc_log state)) (seq 0 (rows*LOUT)).
Proof.
  intros state Inv Done;apply NoDup_Permutation;[apply (tci_nodup _ Inv)|apply seq_NoDup|].
  intros idx;split.
  - intros Member;apply in_map_iff in Member as [[i v] [E Member]];cbn in E;subst i.
    destruct (tci_sound _ Inv idx v Member) as [Bound _];apply in_seq;lia.
  - intros Member;apply in_seq in Member as [_ Bound];cbn in Bound.
    destruct (tc_warp_outputs_complete idx (fun _ _=>0%Z) Bound) as [Tile [Wp _]].
    rewrite <-tc_out_tile_decomposition in Tile.
    pose proof (tc_block_count_bound _ _ (tc_out_block_bound idx) Tile) as CB.
    rewrite <-(Done (tc_out_block idx) (tc_out_warp idx) (tc_out_block_bound idx) Wp) in CB.
    destruct (tci_complete _ Inv idx Bound CB) as [v Member];apply in_map_iff;exists (idx,v);split;[reflexivity|exact Member].
Qed.

(** ** Progress under the device premises *)
(** The device premises of an admissible TF32 m16n8k8 profile (#561). *)
Variable params:mma_tf32_parameters.
Hypothesis Admissible:tc_profile_admissible params.
Hypothesis Conforming:mma_tf32_numerical_conformance params native.
Hypothesis Responds:mma_tf32_native_responds_at params native.
Hypothesis WeightsValid:tc_words_valid w.
Hypothesis InputsValid:tc_words_valid x.

Theorem tc_values_exist : forall tile wp,wp<tc_warps s -> exists V,tc_warp_values native s rows w x tile wp V.
Proof.
  intros tile wp Wp;unfold tc_warp_values.
  set (b:=tc_tile_batch s tile);set (n0:=tc_tile_start s tile).
  destruct (tc_guardb s w x b n0) eqn:Guard.
  - destruct (tc_finite_choice (fun row p v=>b*tc_out_channels s+16*wp+row<rows -> n0+p<tc_out_length s ->
      tc_native_chain native s w x b n0 wp (p/8) row (p mod 8) (seq 0 (tc_steps s)) 0%Z v) 16 (tc_tile s))
      as [V HV].
    + intros row p Row P.
      destruct (Nat.ltb_spec (n0+p) (tc_out_length s)) as [Active|Inactive].
      * destruct (tc_guarded_output_exists_at s w x b n0 wp row p ShapeValid WeightsValid InputsValid Guard Wp Row P Active
          params Admissible native Conforming Responds) as [v Chain].
        exists v;intros;exact Chain.
      * exists 0%Z;intros _ Active;lia.
    + exists V;intros row p Row P Ar Aj;apply HV;assumption.
  - exists (fun row p=>tc_source_value s w x b (16*wp+row) (n0+p));intros;reflexivity.
Qed.

Lemma tc_count_tile : forall bid c,bid<grid -> c<tc_block_count s rows grid bid -> tc_block_tile grid bid c<tc_tiles s rows.
Proof.
  intros bid c B C;unfold tc_block_count,tc_block_tile in *.
  destruct (Nat.ltb_spec bid (tc_tiles s rows)) as [T|T];[|lia].
  assert (c*grid<=tc_tiles s rows-bid+grid-1-grid).
  { assert (c+1<=(tc_tiles s rows-bid+grid-1)/grid) by lia.
    assert ((c+1)*grid<=(tc_tiles s rows-bid+grid-1)/grid*grid) by (apply Nat.mul_le_mono_r;lia).
    pose proof (Nat.div_mod (tc_tiles s rows-bid+grid-1) grid ltac:(lia)).
    pose proof (Nat.mod_upper_bound (tc_tiles s rows-bid+grid-1) grid ltac:(lia));nia. }
  lia.
Qed.
Theorem tc_maximal_finished : forall state,tc_run_inv state ->
  (forall action next,~tc_step native s rows grid w x action state next) -> tc_finished s rows grid state.
Proof.
  intros state Inv Stuck bid wp B W.
  destruct (Nat.eq_dec (tc_progress state bid wp) (tc_block_count s rows grid bid)) as [E|N];[exact E|exfalso].
  pose proof (tci_bound _ Inv bid wp B W) as Bound.
  assert (Less:tc_progress state bid wp<tc_block_count s rows grid bid) by lia.
  destruct (tc_values_exist (tc_block_tile grid bid (tc_progress state bid wp)) wp W) as [V Values].
  apply (Stuck (bid,wp) _ (TcStep native s rows grid w x bid wp state V B W (tc_count_tile bid _ B Less) Values)).
Qed.

(** Remaining work: the number of tiles still to be completed. *)
Definition tc_nsum n (f:nat->nat) := fold_right Nat.add 0 (map f (seq 0 n)).
Lemma tc_nsum_le : forall n f g,(forall i,i<n -> f i<=g i) -> tc_nsum n f<=tc_nsum n g.
Proof.
  intros n f g H;unfold tc_nsum;induction n;[cbn;lia|].
  rewrite seq_S,!map_app,!fold_right_app;cbn.
  assert (Init:forall (l:list nat) z,fold_right Nat.add z l=fold_right Nat.add 0 l+z)
    by (induction l;intros;cbn;[lia|rewrite IHl;lia]).
  rewrite (Init (map f (seq 0 n))),(Init (map g (seq 0 n))).
  specialize (IHn ltac:(intros;apply H;lia));pose proof (H n ltac:(lia));lia.
Qed.
Lemma tc_nsum_lt : forall n f g i0,(forall i,i<n -> f i<=g i) -> i0<n -> f i0<g i0 -> tc_nsum n f<tc_nsum n g.
Proof.
  intros n f g i0 H I0 Lt;unfold tc_nsum;induction n;[lia|].
  rewrite seq_S,!map_app,!fold_right_app;cbn.
  assert (Init:forall (l:list nat) z,fold_right Nat.add z l=fold_right Nat.add 0 l+z)
    by (induction l;intros;cbn;[lia|rewrite IHl;lia]).
  rewrite (Init (map f (seq 0 n))),(Init (map g (seq 0 n))).
  destruct (Nat.eq_dec i0 n) as [->|Other].
  - pose proof (tc_nsum_le n f g ltac:(intros;apply H;lia));unfold tc_nsum in H0;lia.
  - specialize (IHn ltac:(intros;apply H;lia) ltac:(lia));pose proof (H n ltac:(lia));lia.
Qed.
Definition tc_work state :=
  tc_nsum grid (fun bid=>tc_nsum (tc_warps s) (fun wp=>tc_block_count s rows grid bid-tc_progress state bid wp)).
Lemma tc_step_work : forall action state next,tc_run_inv state ->
  tc_step native s rows grid w x action state next -> tc_work next<tc_work state.
Proof.
  intros action state next Inv Step;destruct Step as [bid wp state V B Wp tile Tile Values];unfold tc_work;cbn [tc_progress].
  pose proof (tc_block_count_bound bid _ B Tile) as CB.
  apply (tc_nsum_lt _ _ _ bid);[|exact B|].
  - intros bid' B';apply tc_nsum_le;intros wp' W';unfold tc_set_progress.
    destruct (Nat.eqb_spec bid' bid) as [->|N1],(Nat.eqb_spec wp' wp) as [->|N2];cbn [andb];lia.
  - apply (tc_nsum_lt _ _ _ wp);[|exact Wp|].
    + intros wp' W';unfold tc_set_progress;rewrite Nat.eqb_refl;destruct (Nat.eqb_spec wp' wp) as [->|N2];cbn [andb];lia.
    + unfold tc_set_progress;rewrite !Nat.eqb_refl;cbn;lia.
Qed.
Theorem tc_finished_run_exists : forall state,tc_run_inv state ->
  exists actions final,tc_run native s rows grid w x actions state final /\ tc_finished s rows grid final.
Proof.
  intros state Inv.
  remember (tc_work state) as n eqn:Work;revert state Inv Work.
  induction n as [n IH] using (well_founded_induction lt_wf);intros state Inv Work.
  destruct (tc_all_or_open (fun bid wp=>tc_progress state bid wp=tc_block_count s rows grid bid) grid (tc_warps s)
    (fun bid wp=>Nat.eq_dec _ _)) as [All|[bid [wp [B [W Open]]]]].
  - exists [],state;split;[constructor|exact All].
  -
    pose proof (tci_bound _ Inv bid wp B W) as Bound.
    assert (Less:tc_progress state bid wp<tc_block_count s rows grid bid) by lia.
    destruct (tc_values_exist (tc_block_tile grid bid (tc_progress state bid wp)) wp W) as [V Values].
    pose proof (TcStep native s rows grid w x bid wp state V B W (tc_count_tile bid _ B Less) Values) as Step.
    set (next:={|tc_progress:=tc_set_progress (tc_progress state) bid wp (S (tc_progress state bid wp));
      tc_log:=rev (tc_warp_outputs s rows (tc_block_tile grid bid (tc_progress state bid wp)) wp V)++tc_log state|}) in Step.
    destruct (IH (tc_work next) ltac:(rewrite Work;exact (tc_step_work _ _ _ Inv Step)) next
      (tc_step_inv _ _ _ Inv Step) eq_refl) as [actions [final [Run Finished]]].
    exists ((bid,wp)::actions),final;split;[econstructor;[exact Step|exact Run]|exact Finished].
Qed.
End Runs.

(** Runs of the Winograd machine (#466). Every reachable state publishes each output at most once,
    with its declared word; a finished state publishes every active output; every maximal run is
    finished and a finished run exists. The tiles partition the outputs: an output's tile is its
    batch, row group and column group of 2x2 tiles, and its slot is its 2x2 tile in the group and
    its position in that tile. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Arith.Arith Lia Sorting.Permutation.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction WinogradConv.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaRuns.
From Kcert.Analyses.tf32conv Require Import Tf32ConvRuns.
Import ListNotations.
Open Scope nat_scope.

Section Runs.
Variable s:wg_shape.
Variable g:wg_geometry.
Variables rows grid:nat.
Variables W X:nat->Z.
Hypothesis ShapeValid:wg_shape_validb s=true.
Hypothesis GeometryValid:wg_geometry_validb g=true.
Hypothesis GridPositive:0<grid.
Let OC:=wg_oc s.
Let OP:=wg_out_plane s.
Let OH:=wg_out_h s.
Let OW:=wg_out_w s.
Let TPB:=wg_tiles_per_batch s g.
Let CT:=wg_col_tiles s g.
Let RT:=wg_row_tiles s g.
Let TR:=wq_trows g.
Let TC:=wq_tcols g.
Let NW:=wg_workers g grid.

Lemma wg_positive : 0<OC /\ 0<OH /\ 0<OW /\ 0<TR /\ 0<TC /\ 0<NW /\ 0<RT /\ 0<CT /\ 0<TPB /\ OP=OH*OW.
Proof.
  unfold wg_shape_validb in ShapeValid;repeat rewrite Bool.andb_true_iff in ShapeValid.
  destruct ShapeValid as [[[[[[[[[O _] _] _] _] _] _] _] Oh] Ow];apply Nat.ltb_lt in O,Oh,Ow.
  unfold wg_geometry_validb in GeometryValid;repeat rewrite Bool.andb_true_iff in GeometryValid.
  destruct GeometryValid as [[T0 C0] G0];apply Nat.ltb_lt in T0,C0,G0.
  assert (A:0<OH) by (unfold OH,wg_out_h;lia).
  assert (B:0<OW) by (unfold OW,wg_out_w;lia).
  assert (R:0<RT).
  { unfold RT,wg_row_tiles,wg_tiles_h;fold OH;apply Nat.div_str_pos;split;[lia|].
    assert (1<=(OH+1)/2) by (apply Nat.div_le_lower_bound;lia);lia. }
  assert (C:0<CT).
  { unfold CT,wg_col_tiles,wg_tiles_w;fold OW;apply Nat.div_str_pos;split;[lia|].
    assert (1<=(OW+1)/2) by (apply Nat.div_le_lower_bound;lia);lia. }
  assert (Tp:0<TPB) by (unfold TPB,wg_tiles_per_batch;fold RT CT;nia).
  assert (Oc:0<OC) by (unfold OC;lia).
  assert (Tr:0<TR) by (unfold TR;lia).
  assert (Tc:0<TC) by (unfold TC;lia).
  assert (Nw:0<NW) by (unfold NW,wg_workers;nia).
  split;[exact Oc|split;[exact A|split;[exact B|split;[exact Tr|split;[exact Tc|split;[exact Nw|
    split;[exact R|split;[exact C|split;[exact Tp|reflexivity]]]]]]]]].
Qed.

(** Coordinates of an output index. *)
Definition wg_out_row idx := idx/OP.
Definition wg_out_pos idx := idx mod OP.
Definition wg_out_channel idx := wg_out_row idx mod OC.
Definition wg_out_batch idx := wg_out_row idx/OC.
Definition wg_out_oh idx := wg_out_pos idx/OW.
Definition wg_out_ow idx := wg_out_pos idx mod OW.
Definition wg_out_tile idx := wg_out_batch idx*TPB+(wg_out_oh idx/2/TR)*CT+wg_out_ow idx/2/TC.
Definition wg_out_slot idx := (((wg_out_oh idx/2) mod TR*TC+(wg_out_ow idx/2) mod TC)*2+wg_out_oh idx mod 2)*2+wg_out_ow idx mod 2.
Definition wg_out_block idx := wg_out_tile idx mod NW.
Definition wg_out_count idx := wg_out_tile idx/NW.

(** ** Decomposition of a tile and a slot *)
Lemma wg_tile_decompose : forall t,t=wg_tile_batch s g t*TPB+wg_tile_rgroup s g t*CT+wg_tile_cgroup s g t /\
  wg_tile_cgroup s g t<CT /\ wg_tile_rgroup s g t*CT+wg_tile_cgroup s g t<TPB.
Proof.
  intros t;destruct wg_positive as [_ [_ [_ [_ [_ [_ [Rt [Ct [Tp _]]]]]]]]].
  unfold wg_tile_batch,wg_tile_rgroup,wg_tile_cgroup,wg_tile_within;fold TPB CT.
  pose proof (Nat.div_mod t TPB ltac:(lia)) as E1;pose proof (Nat.mod_upper_bound t TPB ltac:(lia)) as L1.
  pose proof (Nat.div_mod (t mod TPB) CT ltac:(lia)) as E2;pose proof (Nat.mod_upper_bound (t mod TPB) CT ltac:(lia)).
  split;[lia|split;lia].
Qed.

Lemma wg_slot_parts : forall n,n<wg_slots g ->
  n=((n/4/TC*TC+n/4 mod TC)*2+n/2 mod 2)*2+n mod 2 /\ n/4/TC<TR /\ n/4 mod TC<TC /\ n/2 mod 2<2 /\ n mod 2<2.
Proof.
  intros n N;destruct wg_positive as [_ [_ [_ [T0 [C0 _]]]]].
  unfold wg_slots in N;fold TR TC in N.
  pose proof (Nat.div_mod n 2 ltac:(lia));pose proof (Nat.div_mod (n/2) 2 ltac:(lia)).
  assert (Q:n/4=n/2/2) by (rewrite Nat.Div0.div_div;reflexivity).
  pose proof (Nat.div_mod (n/4) TC ltac:(lia)).
  pose proof (Nat.mod_upper_bound n 2 ltac:(lia));pose proof (Nat.mod_upper_bound (n/2) 2 ltac:(lia));
  pose proof (Nat.mod_upper_bound (n/4) TC ltac:(lia)).
  assert (n/4<TR*TC) by (apply Nat.Div0.div_lt_upper_bound;nia).
  assert (n/4/TC<TR) by (apply Nat.Div0.div_lt_upper_bound;nia).
  split;[|repeat split;lia].
  rewrite Q in *;nia.
Qed.

(** An active slot's output recovers its tile and slot. *)
Lemma wg_output_coordinates : forall t oc n,oc<OC -> n<wg_slots g -> wg_slot_activeb s g t n=true ->
  let r:=wg_tile_batch s g t*OC+oc in let idx:=wg_output_index s r (wg_slot_position s g t n) in
  r<rows ->
  idx<rows*OP /\ wg_out_tile idx=t /\ wg_out_channel idx=oc /\ wg_out_slot idx=n /\ wg_out_row idx=r /\
  wg_out_pos idx=wg_slot_position s g t n.
Proof.
  intros t oc n Oc N A r idx Rr.
  destruct wg_positive as [O0 [Oh0 [Ow0 [T0 [C0 [_ [Rt [Ct [Tp OPE]]]]]]]]].
  destruct (wg_tile_decompose t) as [Dt [Cgl Wl]].
  destruct (wg_slot_parts n N) as [Nd [Trl [Tcl [Pl Ql]]]].
  unfold wg_slot_activeb in A;apply Bool.andb_true_iff in A as [AH AW];apply Nat.ltb_lt in AH,AW;fold OH OW in AH,AW.
  set (oh:=wg_slot_oh s g t n) in *;set (ow:=wg_slot_ow s g t n) in *.
  set (p:=wg_slot_position s g t n).
  assert (Pv:p=oh*OW+ow) by reflexivity.
  assert (PB:p<OP) by (rewrite OPE;nia).
  unfold wg_output_index in idx;fold OP in idx.
  assert (Row:wg_out_row idx=r) by (unfold wg_out_row,idx;apply (tc_div_eq _ _ _ p);lia).
  assert (Pos:wg_out_pos idx=p) by (unfold wg_out_pos,idx;apply (tc_mod_eq _ _ r);lia).
  assert (Cn:wg_out_channel idx=oc) by (unfold wg_out_channel;rewrite Row;apply (tc_mod_eq _ _ (wg_tile_batch s g t));unfold r;lia).
  assert (Bt:wg_out_batch idx=wg_tile_batch s g t) by (unfold wg_out_batch;rewrite Row;apply (tc_div_eq _ _ _ oc);unfold r;lia).
  assert (Eoh:wg_out_oh idx=oh) by (unfold wg_out_oh;rewrite Pos;apply (tc_div_eq _ _ _ ow);lia).
  assert (Eow:wg_out_ow idx=ow) by (unfold wg_out_ow;rewrite Pos;apply (tc_mod_eq _ _ oh);lia).
  set (rg:=wg_tile_rgroup s g t) in *;set (cg:=wg_tile_cgroup s g t) in *.
  assert (OhE:oh=2*(rg*TR+n/4/TC)+n/2 mod 2) by reflexivity.
  assert (OwE:ow=2*(cg*TC+n/4 mod TC)+n mod 2) by reflexivity.
  assert (Ti:oh/2=rg*TR+n/4/TC) by (apply (tc_div_eq _ _ _ (n/2 mod 2));lia).
  assert (Tj:ow/2=cg*TC+n/4 mod TC) by (apply (tc_div_eq _ _ _ (n mod 2));lia).
  assert (P2:oh mod 2=n/2 mod 2) by (apply (tc_mod_eq _ _ (rg*TR+n/4/TC));lia).
  assert (Q2:ow mod 2=n mod 2) by (apply (tc_mod_eq _ _ (cg*TC+n/4 mod TC));lia).
  split;[unfold idx;assert ((r+1)*OP<=rows*OP) by (apply Nat.mul_le_mono_r;lia);lia|].
  split;[|split;[exact Cn|split;[|split;[exact Row|exact Pos]]]].
  - unfold wg_out_tile;rewrite Bt,Eoh,Eow,Ti,Tj.
    rewrite (tc_div_eq (rg*TR+n/4/TC) TR rg (n/4/TC)) by lia.
    rewrite (tc_div_eq (cg*TC+n/4 mod TC) TC cg (n/4 mod TC)) by lia.
    symmetry;exact Dt.
  - unfold wg_out_slot;rewrite Eoh,Eow,Ti,Tj,P2,Q2.
    rewrite (tc_mod_eq (rg*TR+n/4/TC) TR rg (n/4/TC)) by lia.
    rewrite (tc_mod_eq (cg*TC+n/4 mod TC) TC cg (n/4 mod TC)) by lia.
    symmetry;exact Nd.
Qed.

Lemma wg_tile_outputs_member : forall t idx v,In (idx,v) (wg_tile_outputs s g rows W X t) ->
  exists oc n,oc<OC /\ n<wg_slots g /\ wg_slot_activeb s g t n=true /\ wg_tile_batch s g t*OC+oc<rows /\
  idx=wg_output_index s (wg_tile_batch s g t*OC+oc) (wg_slot_position s g t n) /\ v=wg_value s W X idx.
Proof.
  intros t idx v Member;unfold wg_tile_outputs in Member.
  apply in_flat_map in Member as [oc [Oc Member]];apply in_seq in Oc.
  apply in_flat_map in Member as [n [Nn Member]];apply in_seq in Nn.
  destruct (wg_slot_activeb s g t n && Nat.ltb _ rows) eqn:Active;[|contradiction].
  apply Bool.andb_true_iff in Active as [An Ar];apply Nat.ltb_lt in Ar.
  destruct Member as [Same|[]];injection Same as <- <-.
  exists oc,n;repeat split;try (unfold OC;lia);assumption.
Qed.
Lemma wg_tile_outputs_coordinates : forall t idx v,In (idx,v) (wg_tile_outputs s g rows W X t) ->
  idx<rows*OP /\ wg_out_tile idx=t /\ v=wg_value s W X idx.
Proof.
  intros t idx v Member.
  destruct (wg_tile_outputs_member t idx v Member) as [oc [n [Oc [N [A [Ar [Idx Val]]]]]]].
  destruct (wg_output_coordinates t oc n Oc N A Ar) as [Bound [Tile _]].
  rewrite <-Idx in Bound,Tile;split;[exact Bound|split;[exact Tile|exact Val]].
Qed.
Lemma wg_tile_outputs_nodup : forall t,NoDup (map fst (wg_tile_outputs s g rows W X t)).
Proof.
  intros t.
  apply NoDup_map_inv with (f:=fun idx=>(wg_out_channel idx,wg_out_slot idx)).
  rewrite map_map;unfold wg_tile_outputs.
  set (b:=wg_tile_batch s g t).
  set (F:=fun oc n=>if wg_slot_activeb s g t n && Nat.ltb (b*wg_oc s+oc) rows
     then [(wg_output_index s (b*wg_oc s+oc) (wg_slot_position s g t n),
       wg_value s W X (wg_output_index s (b*wg_oc s+oc) (wg_slot_position s g t n)))] else []).
  change (NoDup (map (fun x0=>(wg_out_channel (fst x0),wg_out_slot (fst x0))) (flat_map (fun oc=>flat_map (fun n=>F oc n)
    (seq 0 (wg_slots g))) (seq 0 (wg_oc s))))).
  assert (Key:forall oc n,oc<OC -> n<wg_slots g ->
    F oc n=[] \/ map (fun x0=>(wg_out_channel (fst x0),wg_out_slot (fst x0))) (F oc n)=[(oc,n)]).
  { intros oc n Oc N;unfold F;destruct (wg_slot_activeb s g t n && _) eqn:A;[right|left;reflexivity].
    apply Bool.andb_true_iff in A as [A Ar];apply Nat.ltb_lt in Ar.
    destruct (wg_output_coordinates t oc n Oc N A Ar) as [_ [_ [Em [En _]]]].
    cbn [map fst];f_equal;f_equal;[exact Em|exact En]. }
  assert (Gen:forall ms,NoDup ms -> (forall m,In m ms -> m<OC) ->
    NoDup (map (fun x0=>(wg_out_channel (fst x0),wg_out_slot (fst x0))) (flat_map (fun m=>flat_map (fun n=>F m n)
      (seq 0 (wg_slots g))) ms)) /\
    (forall mn,In mn (map (fun x0=>(wg_out_channel (fst x0),wg_out_slot (fst x0))) (flat_map (fun m=>flat_map (fun n=>F m n)
      (seq 0 (wg_slots g))) ms)) -> In (fst mn) ms)).
  { intros ms;induction ms as [|m ms IH];intros Nd Bnd;[split;[constructor|intros ? []]|].
    inversion Nd as [|? ? NotIn Nd'];subst.
    destruct (IH Nd' ltac:(intros;apply Bnd;right;assumption)) as [IHn IHm].
    assert (Inner:forall ns,NoDup ns -> (forall n,In n ns -> n<wg_slots g) ->
      NoDup (map (fun x0=>(wg_out_channel (fst x0),wg_out_slot (fst x0))) (flat_map (fun n=>F m n) ns)) /\
      (forall mn,In mn (map (fun x0=>(wg_out_channel (fst x0),wg_out_slot (fst x0))) (flat_map (fun n=>F m n) ns)) ->
        fst mn=m /\ In (snd mn) ns)).
    { induction ns as [|n ns IHs];intros NdN BndN;[split;[constructor|intros ? []]|].
      inversion NdN as [|? ? NotInN NdN'];subst.
      destruct (IHs NdN' ltac:(intros;apply BndN;right;assumption)) as [IHsn IHsm].
      cbn [flat_map];rewrite map_app.
      destruct (Key m n (Bnd m (or_introl eq_refl)) (BndN n (or_introl eq_refl))) as [Empty|One];rewrite ?Empty,?One;cbn [map app].
      - split;[exact IHsn|intros mn Mem;destruct (IHsm mn Mem);split;[assumption|right;assumption]].
      - split.
        + constructor;[|exact IHsn].
          intros Mem;destruct (IHsm (m,n) Mem) as [_ Bad];contradiction.
        + intros mn [<-|Mem];[split;[reflexivity|left;reflexivity]|destruct (IHsm mn Mem);split;[assumption|right;assumption]]. }
    destruct (Inner (seq 0 (wg_slots g)) (seq_NoDup _ _) ltac:(intros n Nn;apply in_seq in Nn;lia)) as [In1 In2].
    cbn [flat_map];rewrite map_app.
    split.
    - apply NoDup_app;[exact In1|exact IHn|].
      intros mn Here There;destruct (In2 mn Here) as [E _];pose proof (IHm mn There) as Mem;rewrite E in Mem;contradiction.
    - intros mn Mem;apply in_app_or in Mem as [Here|There];[left;symmetry;apply (In2 mn Here)|right;apply IHm,There]. }
  apply (proj1 (Gen (seq 0 (wg_oc s)) (seq_NoDup _ _) ltac:(intros m Mm;apply in_seq in Mm;unfold OC;lia))).
Qed.

(** Every active output belongs to a tile and is published by it. *)
Lemma wg_tile_outputs_complete : forall idx,idx<rows*OP ->
  wg_out_tile idx<wg_tiles s g rows /\ In (idx,wg_value s W X idx) (wg_tile_outputs s g rows W X (wg_out_tile idx)).
Proof.
  intros idx Bound.
  destruct wg_positive as [O0 [Oh0 [Ow0 [T0 [C0 [_ [Rt [Ct [Tp OPE]]]]]]]]].
  set (r:=wg_out_row idx);set (j:=wg_out_pos idx).
  assert (Idx:idx=r*OP+j) by (unfold r,j,wg_out_row,wg_out_pos;pose proof (Nat.div_mod idx OP ltac:(lia));lia).
  assert (Jl:j<OP) by (unfold j,wg_out_pos;apply Nat.mod_upper_bound;lia).
  assert (Rl:r<rows) by (unfold r,wg_out_row;apply Nat.Div0.div_lt_upper_bound;lia).
  set (b:=wg_out_batch idx);set (oc:=wg_out_channel idx).
  assert (Rd:r=b*OC+oc) by (unfold b,oc,wg_out_batch,wg_out_channel;fold r;pose proof (Nat.div_mod r OC ltac:(lia));lia).
  assert (Ocl:oc<OC) by (unfold oc,wg_out_channel;apply Nat.mod_upper_bound;lia).
  set (oh:=wg_out_oh idx);set (ow:=wg_out_ow idx).
  assert (Jd:j=oh*OW+ow) by (unfold oh,ow,wg_out_oh,wg_out_ow;fold j;pose proof (Nat.div_mod j OW ltac:(lia));lia).
  assert (Owl:ow<OW) by (unfold ow,wg_out_ow;apply Nat.mod_upper_bound;lia).
  assert (Ohl:oh<OH) by (unfold oh,wg_out_oh;fold j;apply Nat.Div0.div_lt_upper_bound;nia).
  set (ti:=oh/2);set (tj:=ow/2).
  assert (OhE:oh=2*ti+oh mod 2) by (apply Nat.div_mod;lia).
  assert (OwE:ow=2*tj+ow mod 2) by (apply Nat.div_mod;lia).
  assert (Tih:ti<wg_tiles_h s).
  { unfold wg_tiles_h;fold OH;apply (Nat.lt_le_trans _ ((oh+2)/2));
      [rewrite (tc_div_eq (oh+2) 2 (ti+1) (oh mod 2)) by (pose proof (Nat.mod_upper_bound oh 2);lia);lia|apply Nat.Div0.div_le_mono;lia]. }
  assert (Tjw:tj<wg_tiles_w s).
  { unfold wg_tiles_w;fold OW;apply (Nat.lt_le_trans _ ((ow+2)/2));
      [rewrite (tc_div_eq (ow+2) 2 (tj+1) (ow mod 2)) by (pose proof (Nat.mod_upper_bound ow 2);lia);lia|apply Nat.Div0.div_le_mono;lia]. }
  set (rg:=ti/TR);set (cg:=tj/TC).
  assert (Rgl:rg<RT).
  { unfold rg,RT,wg_row_tiles;fold TR;apply Nat.Div0.div_lt_upper_bound.
    pose proof (Nat.div_mod (wg_tiles_h s+TR-1) TR ltac:(lia)).
    pose proof (Nat.mod_upper_bound (wg_tiles_h s+TR-1) TR ltac:(lia));nia. }
  assert (Cgl:cg<CT).
  { unfold cg,CT,wg_col_tiles;fold TC;apply Nat.Div0.div_lt_upper_bound.
    pose proof (Nat.div_mod (wg_tiles_w s+TC-1) TC ltac:(lia)).
    pose proof (Nat.mod_upper_bound (wg_tiles_w s+TC-1) TC ltac:(lia));nia. }
  assert (Tile:wg_out_tile idx=b*TPB+rg*CT+cg) by reflexivity.
  assert (Bl:b<wg_active_batches s rows).
  { unfold wg_active_batches;fold OC;apply (Nat.lt_le_trans _ ((r+OC)/OC));
      [rewrite (tc_div_eq (r+OC) OC (b+1) oc) by lia;lia|apply Nat.Div0.div_le_mono;lia]. }
  assert (Wl:rg*CT+cg<TPB) by (unfold TPB,wg_tiles_per_batch;fold RT CT;nia).
  split;[rewrite Tile;unfold wg_tiles;fold TPB;assert ((b+1)*TPB<=wg_active_batches s rows*TPB) by (apply Nat.mul_le_mono_r;lia);nia|].
  set (t:=wg_out_tile idx) in *.
  assert (TB:wg_tile_batch s g t=b) by (unfold wg_tile_batch;fold TPB;rewrite Tile;apply (tc_div_eq _ _ _ (rg*CT+cg));lia).
  assert (TW:wg_tile_within s g t=rg*CT+cg) by (unfold wg_tile_within;fold TPB;rewrite Tile;apply (tc_mod_eq _ _ b);lia).
  assert (TRg:wg_tile_rgroup s g t=rg) by (unfold wg_tile_rgroup;fold CT;rewrite TW;apply (tc_div_eq _ _ _ cg);lia).
  assert (TCg:wg_tile_cgroup s g t=cg) by (unfold wg_tile_cgroup;fold CT;rewrite TW;apply (tc_mod_eq _ _ rg);lia).
  set (n:=wg_out_slot idx).
  assert (Nd:n=((ti mod TR*TC+tj mod TC)*2+oh mod 2)*2+ow mod 2) by reflexivity.
  pose proof (Nat.mod_upper_bound ti TR ltac:(lia));pose proof (Nat.mod_upper_bound tj TC ltac:(lia));
  pose proof (Nat.mod_upper_bound oh 2 ltac:(lia));pose proof (Nat.mod_upper_bound ow 2 ltac:(lia)).
  assert (Nl:n<wg_slots g).
  { unfold wg_slots;fold TR TC;rewrite Nd.
    assert ((ti mod TR*TC+tj mod TC+1)*4<=TR*TC*4) by (apply Nat.mul_le_mono_r;nia);nia. }
  assert (N4:n/4=ti mod TR*TC+tj mod TC).
  { rewrite Nd;apply (tc_div_eq _ _ _ ((oh mod 2)*2+ow mod 2));lia. }
  assert (N2:n/2 mod 2=oh mod 2).
  { rewrite Nd;rewrite (tc_div_eq _ 2 ((ti mod TR*TC+tj mod TC)*2+oh mod 2) (ow mod 2)) by lia.
    apply (tc_mod_eq _ _ (ti mod TR*TC+tj mod TC));lia. }
  assert (N1:n mod 2=ow mod 2) by (rewrite Nd;apply (tc_mod_eq _ _ ((ti mod TR*TC+tj mod TC)*2+oh mod 2));lia).
  assert (N4a:n/4/TC=ti mod TR) by (rewrite N4;apply (tc_div_eq _ _ _ (tj mod TC));lia).
  assert (N4b:n/4 mod TC=tj mod TC) by (rewrite N4;apply (tc_mod_eq _ _ (ti mod TR));lia).
  assert (TiE:ti=rg*TR+ti mod TR) by (unfold rg;pose proof (Nat.div_mod ti TR ltac:(lia));lia).
  assert (TjE:tj=cg*TC+tj mod TC) by (unfold cg;pose proof (Nat.div_mod tj TC ltac:(lia));lia).
  assert (SOh:wg_slot_oh s g t n=oh) by (unfold wg_slot_oh;fold TR TC;rewrite TRg,N4a,N2;lia).
  assert (SOw:wg_slot_ow s g t n=ow) by (unfold wg_slot_ow;fold TC;rewrite TCg,N4b,N1;lia).
  assert (Active:wg_slot_activeb s g t n=true).
  { unfold wg_slot_activeb;rewrite SOh,SOw;apply Bool.andb_true_iff;split;apply Nat.ltb_lt;fold OH OW;lia. }
  assert (Pos:wg_slot_position s g t n=j) by (unfold wg_slot_position;rewrite SOh,SOw;fold OW;lia).
  unfold wg_tile_outputs;rewrite TB.
  apply in_flat_map;exists oc;split;[apply in_seq;unfold OC in Ocl;lia|].
  apply in_flat_map;exists n;split;[apply in_seq;lia|].
  rewrite Active,Pos;fold OC.
  replace (b*OC+oc) with r by lia.
  apply Nat.ltb_lt in Rl as Rl';rewrite Rl';cbn [andb].
  assert (Ix:wg_output_index s r j=idx) by (unfold wg_output_index;fold OP;lia).
  rewrite Ix;left;reflexivity.
Qed.
Lemma wg_nw_positive : 0<NW.
Proof. destruct wg_positive as [_ [_ [_ [_ [_ [N _]]]]]];exact N. Qed.

(** ** Reachable states *)
Record wg_run_inv (state:tg_state) : Prop := {
  wgi_outside:forall bid,~bid<NW -> tg_progress state bid=0;
  wgi_bound:forall bid,bid<NW -> tg_progress state bid<=wg_worker_count s g rows grid bid;
  wgi_nodup:NoDup (map fst (tg_log state));
  wgi_sound:forall idx v,In (idx,v) (tg_log state) -> idx<rows*OP /\
    wg_out_count idx<tg_progress state (wg_out_block idx) /\ v=wg_value s W X idx;
  wgi_complete:forall idx,idx<rows*OP -> wg_out_count idx<tg_progress state (wg_out_block idx) ->
    exists v,In (idx,v) (tg_log state)}.
Lemma wg_initial_inv : wg_run_inv tg_initial.
Proof. pose proof wg_nw_positive as NWp. constructor;cbn;intros;try lia;try constructor;try contradiction. Qed.

Lemma wg_block_tile_block : forall bid c,bid<NW -> (tc_block_tile NW bid c) mod NW=bid /\ (tc_block_tile NW bid c)/NW=c.
Proof. pose proof wg_nw_positive as NWp. intros bid c B;unfold tc_block_tile;split;[apply (tc_mod_eq _ _ c bid)|apply (tc_div_eq _ _ c bid)];lia. Qed.
Lemma wg_worker_count_bound : forall bid c,bid<NW -> tc_block_tile NW bid c<wg_tiles s g rows -> c<wg_worker_count s g rows grid bid.
Proof. pose proof wg_nw_positive as NWp.
  intros bid c B T;unfold wg_worker_count,tc_block_tile in *.
  destruct (Nat.ltb_spec bid (wg_tiles s g rows));[|lia].
  apply (Nat.lt_le_trans _ ((c*NW+NW)/NW));[rewrite (Nat.div_add_l c NW NW) by lia;rewrite Nat.div_same by lia;lia|].
  apply Nat.Div0.div_le_mono;lia.
Qed.
Lemma wg_out_block_bound : forall idx,wg_out_block idx<NW.
Proof. pose proof wg_nw_positive as NWp. intros;apply Nat.mod_upper_bound;lia. Qed.
Lemma wg_out_tile_decomposition : forall idx,tc_block_tile NW (wg_out_block idx) (wg_out_count idx)=wg_out_tile idx.
Proof. pose proof wg_nw_positive as NWp. intros;unfold tc_block_tile,wg_out_block,wg_out_count;pose proof (Nat.div_mod (wg_out_tile idx) NW ltac:(lia));lia. Qed.

Theorem wg_step_inv : forall action state next,wg_run_inv state ->
  wg_machine_step s g rows grid W X action state next -> wg_run_inv next.
Proof. pose proof wg_nw_positive as NWp.
  intros action state next Inv Step;destruct Step as [bid state B t Tile];fold NW in B,(value of t).
  set (c:=tg_progress state bid) in *.
  destruct (wg_block_tile_block bid c B) as [TB TCq];fold t in TB,TCq.
  assert (CB:c<wg_worker_count s g rows grid bid) by (apply wg_worker_count_bound;assumption).
  assert (Prog:forall bid',tg_set_progress (tg_progress state) bid (S c) bid'=
    if Nat.eqb bid' bid then S c else tg_progress state bid') by reflexivity.
  constructor;cbn [tg_progress tg_log].
  - intros bid' Out;rewrite Prog;destruct (Nat.eqb_spec bid' bid) as [E|N];[rewrite E in Out;contradiction|apply (wgi_outside _ Inv);assumption].
  - intros bid' B';rewrite Prog;destruct (Nat.eqb_spec bid' bid) as [E|N];[rewrite E;lia|apply (wgi_bound _ Inv);assumption].
  - rewrite map_app,map_rev;apply NoDup_app.
    + apply NoDup_rev,wg_tile_outputs_nodup.
    + apply (wgi_nodup _ Inv).
    + intros idx Fresh Old.
      apply in_rev in Fresh;apply in_map_iff in Fresh as [[i v] [E Fresh]];cbn in E;subst i.
      apply in_map_iff in Old as [[i v'] [E Old]];cbn in E;subst i.
      destruct (wg_tile_outputs_coordinates t idx v Fresh) as [_ [OT _]].
      destruct (wgi_sound _ Inv idx v' Old) as [_ [Count _]].
      unfold wg_out_block,wg_out_count in Count;rewrite OT,TB,TCq in Count;lia.
  - intros idx v Member;apply in_app_or in Member as [Fresh|Old].
    + apply in_rev in Fresh.
      destruct (wg_tile_outputs_coordinates t idx v Fresh) as [Bound [OT Val]].
      split;[exact Bound|split;[|exact Val]].
      rewrite Prog;unfold wg_out_block,wg_out_count;rewrite OT,TB,TCq,Nat.eqb_refl;lia.
    + destruct (wgi_sound _ Inv idx v Old) as [Bound [Count Rel]];split;[exact Bound|split;[|exact Rel]].
      rewrite Prog;destruct (Nat.eqb_spec (wg_out_block idx) bid) as [E|N];[|exact Count].
      rewrite E in Count;fold c in Count;lia.
  - intros idx Bound Count;rewrite Prog in Count.
    destruct (Nat.eqb_spec (wg_out_block idx) bid) as [E|N].
    + destruct (Nat.eq_dec (wg_out_count idx) c) as [Same|Other].
      * destruct (wg_tile_outputs_complete idx Bound) as [_ Member].
        assert (OT:wg_out_tile idx=t) by (rewrite <-wg_out_tile_decomposition,E,Same;reflexivity).
        rewrite OT in Member;eexists;apply in_or_app;left;apply (proj1 (in_rev _ _)),Member.
      * destruct (wgi_complete _ Inv idx Bound) as [v Old];[rewrite E;fold c;lia|].
        exists v;apply in_or_app;right;exact Old.
    + destruct (wgi_complete _ Inv idx Bound Count) as [v Old];exists v;apply in_or_app;right;exact Old.
Qed.
Theorem wg_run_inv_preserved : forall actions state final,wg_run_inv state ->
  wg_run s g rows grid W X actions state final -> wg_run_inv final.
Proof. pose proof wg_nw_positive as NWp. intros actions state final Inv Run;induction Run;[exact Inv|apply IHRun;eapply wg_step_inv;eassumption]. Qed.

(** A finished state publishes every active output exactly once. *)
Theorem wg_finished_permutation : forall state,wg_run_inv state -> wg_finished s g rows grid state ->
  Permutation (map fst (tg_log state)) (seq 0 (rows*OP)).
Proof. pose proof wg_nw_positive as NWp.
  intros state Inv Done;apply NoDup_Permutation;[apply (wgi_nodup _ Inv)|apply seq_NoDup|].
  intros idx;split.
  - intros Member;apply in_map_iff in Member as [[i v] [E Member]];cbn in E;subst i.
    destruct (wgi_sound _ Inv idx v Member) as [Bound _];apply in_seq;lia.
  - intros Member;apply in_seq in Member as [_ Bound];cbn in Bound.
    destruct (wg_tile_outputs_complete idx Bound) as [Tile _].
    rewrite <-wg_out_tile_decomposition in Tile.
    pose proof (wg_worker_count_bound _ _ (wg_out_block_bound idx) Tile) as CB.
    rewrite <-(Done (wg_out_block idx) (wg_out_block_bound idx)) in CB.
    destruct (wgi_complete _ Inv idx Bound CB) as [v Member];apply in_map_iff;exists (idx,v);split;[reflexivity|exact Member].
Qed.

(** ** Progress *)
Lemma wg_count_tile : forall bid c,bid<NW -> c<wg_worker_count s g rows grid bid -> tc_block_tile NW bid c<wg_tiles s g rows.
Proof. pose proof wg_nw_positive as NWp.
  intros bid c B Cb;unfold wg_worker_count,tc_block_tile in Cb |- *;change (wg_workers g grid) with NW in Cb.
  destruct (Nat.ltb_spec bid (wg_tiles s g rows)) as [T|T];[|lia].
  assert (c*NW<=wg_tiles s g rows-bid+NW-1-NW).
  { assert (c+1<=(wg_tiles s g rows-bid+NW-1)/NW) by lia.
    assert ((c+1)*NW<=(wg_tiles s g rows-bid+NW-1)/NW*NW) by (apply Nat.mul_le_mono_r;lia).
    pose proof (Nat.div_mod (wg_tiles s g rows-bid+NW-1) NW ltac:(lia)).
    pose proof (Nat.mod_upper_bound (wg_tiles s g rows-bid+NW-1) NW ltac:(lia));nia. }
  lia.
Qed.
Theorem wg_maximal_finished : forall state,wg_run_inv state ->
  (forall action next,~wg_machine_step s g rows grid W X action state next) -> wg_finished s g rows grid state.
Proof. pose proof wg_nw_positive as NWp.
  intros state Inv Stuck bid B.
  destruct (Nat.eq_dec (tg_progress state bid) (wg_worker_count s g rows grid bid)) as [E|N];[exact E|exfalso].
  pose proof (wgi_bound _ Inv bid B) as Bound.
  assert (Less:tg_progress state bid<wg_worker_count s g rows grid bid) by lia.
  apply (Stuck bid _ (WgStep s g rows grid W X bid state B (wg_count_tile bid _ B Less))).
Qed.

Definition wg_work state := tg_nsum NW (fun bid=>wg_worker_count s g rows grid bid-tg_progress state bid).
Lemma wg_step_work : forall action state next,wg_run_inv state ->
  wg_machine_step s g rows grid W X action state next -> wg_work next<wg_work state.
Proof. pose proof wg_nw_positive as NWp.
  intros action state next Inv Step;destruct Step as [bid state B t Tile];fold NW in B,(value of t);unfold wg_work;cbn [tg_progress].
  pose proof (wg_worker_count_bound bid _ B Tile) as CB.
  apply (tg_nsum_lt NW _ _ bid);[|exact B|].
  - intros bid' B';unfold tg_set_progress;destruct (Nat.eqb_spec bid' bid) as [->|N1];lia.
  - unfold tg_set_progress;rewrite Nat.eqb_refl;lia.
Qed.
Theorem wg_finished_run_exists : forall state,wg_run_inv state ->
  exists actions final,wg_run s g rows grid W X actions state final /\ wg_finished s g rows grid final.
Proof. pose proof wg_nw_positive as NWp.
  intros state Inv.
  remember (wg_work state) as k eqn:Work;revert state Inv Work.
  induction k as [k IH] using (well_founded_induction lt_wf);intros state Inv Work.
  destruct (tc_all_or_open (fun bid _=>tg_progress state bid=wg_worker_count s g rows grid bid) NW 1
    (fun bid _=>Nat.eq_dec _ _)) as [All|[bid [z [B [Z Open]]]]].
  - exists [],state;split;[constructor|intros bid B;exact (All bid 0 B ltac:(lia))].
  - pose proof (wgi_bound _ Inv bid B) as Bound.
    assert (Less:tg_progress state bid<wg_worker_count s g rows grid bid) by lia.
    pose proof (WgStep s g rows grid W X bid state B (wg_count_tile bid _ B Less)) as Step.
    set (next:={|tg_progress:=tg_set_progress (tg_progress state) bid (S (tg_progress state bid));
      tg_log:=rev (wg_tile_outputs s g rows W X (tc_block_tile NW bid (tg_progress state bid)))++tg_log state|}) in Step.
    destruct (IH (wg_work next) ltac:(rewrite Work;exact (wg_step_work _ _ _ Inv Step)) next
      (wg_step_inv _ _ _ Inv Step) eq_refl) as [actions [final [Run Finished]]].
    exists (bid::actions),final;split;[econstructor;[exact Step|exact Run]|exact Finished].
Qed.

(** A finished reachable state publishes every active output once with the declared word. *)
Theorem wg_finished_outputs_source : forall state,wg_run_inv state -> wg_finished s g rows grid state ->
  wg_outputs_source s rows (wg_value s W X) state.
Proof.
  intros state Inv Done;split;[exact (wgi_nodup _ Inv)|split;[exact (wg_finished_permutation state Inv Done)|]].
  intros idx v Member;destruct (wgi_sound _ Inv idx v Member) as [_ [_ Value]];exact Value.
Qed.
End Runs.

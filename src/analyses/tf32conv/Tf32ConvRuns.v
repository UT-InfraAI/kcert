(** Runs of the generalized TF32 convolution machine. Every reachable state publishes each output at
    most once, with a value its block may publish; a finished state publishes every active output;
    under the device premise and the progress premise every maximal run is finished and a finished
    run exists. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaChain Tf32MmaOutput Tf32MmaRuns.
From Kcert.Analyses.tf32conv Require Import Tf32ConvShape Tf32ConvOutput.
Import ListNotations.
Open Scope nat_scope.

Lemma tg_in_fst_flat_map : forall (A B C:Type) (f:A->list (B*C)) l y,
  In y (map fst (flat_map f l)) -> exists a,In a l /\ In y (map fst (f a)).
Proof.
  intros A B C f l y;induction l as [|a l IH];cbn;[tauto|].
  rewrite map_app;intros Member;apply in_app_or in Member as [Here|There];[exists a;tauto|].
  destruct (IH There) as [a' [In' Mem]];exists a';tauto.
Qed.

(** Remaining work: the number of tiles still to be completed. *)
Definition tg_nsum n (f:nat->nat) := fold_right Nat.add 0 (map f (seq 0 n)).
Lemma tg_fold_init : forall (l:list nat) z,fold_right Nat.add z l=fold_right Nat.add 0 l+z.
Proof. induction l;intros;cbn;[lia|rewrite IHl;lia]. Qed.
Lemma tg_nsum_le : forall n f g,(forall i,i<n -> f i<=g i) -> tg_nsum n f<=tg_nsum n g.
Proof.
  intros n f g H;unfold tg_nsum;induction n;[cbn;lia|].
  rewrite seq_S,!map_app,!fold_right_app;cbn.
  rewrite (tg_fold_init (map f (seq 0 n))),(tg_fold_init (map g (seq 0 n))).
  specialize (IHn ltac:(intros;apply H;lia));pose proof (H n ltac:(lia));lia.
Qed.
Lemma tg_nsum_lt : forall n f g i0,(forall i,i<n -> f i<=g i) -> i0<n -> f i0<g i0 -> tg_nsum n f<tg_nsum n g.
Proof.
  intros n f g i0 H I0 Lt;unfold tg_nsum;induction n;[lia|].
  rewrite seq_S,!map_app,!fold_right_app;cbn.
  rewrite (tg_fold_init (map f (seq 0 n))),(tg_fold_init (map g (seq 0 n))).
  destruct (Nat.eq_dec i0 n) as [->|Other].
  - pose proof (tg_nsum_le n f g ltac:(intros;apply H;lia));unfold tg_nsum in H0;lia.
  - specialize (IHn ltac:(intros;apply H;lia) ltac:(lia));pose proof (H n ltac:(lia));lia.
Qed.

Section Runs.
Variable native:mma_tf32_dot->Z->Prop.
Variable s:tg_shape.
Variable g:tg_geometry.
Variables rows grid:nat.
Variables w x e:nat->Z.
Hypothesis ShapeValid:tg_shape_validb s=true.
Hypothesis GeometryValid:tg_geometry_validb s g=true.
Hypothesis GridPositive:0<grid.
Let Shape:=tg_shape_validb_facts s ShapeValid.
Let OC:=tg_out_channels s.
Let OP:=tg_out_plane s.
Let MB:=tg_mblocks s g.
Let TPB:=tg_tiles_per_batch s g.

(** The channel blocks cover the channels, the last one possibly with inactive channels (#443). *)
Record tg_geometry_facts : Prop := {
  tgg_mblock:0<tg_mblock g /\ tg_mblock g mod 16=0 /\ OC<=MB*tg_mblock g /\ MB*tg_mblock g<OC+tg_mblock g;
  tgg_cols:0<tg_cols g;
  tgg_trows:0<tg_trows g;
  tgg_slots:tg_cols g*tg_trows g<=tg_slots g}.
Lemma tg_geometry_facts_hold : tg_geometry_facts.
Proof.
  unfold tg_geometry_validb in GeometryValid;repeat rewrite Bool.andb_true_iff in GeometryValid.
  destruct GeometryValid as [[[[[M0 M16] C0] T0] Sl] S8].
  apply Nat.ltb_lt in M0,C0,T0;apply Nat.eqb_eq in M16;apply Nat.leb_le in Sl.
  constructor;try lia.
  split;[lia|split;[lia|]].
  unfold OC,MB,tg_mblocks.
  pose proof (Nat.div_mod (tg_out_channels s+tg_mblock g-1) (tg_mblock g) ltac:(lia)).
  pose proof (Nat.mod_upper_bound (tg_out_channels s+tg_mblock g-1) (tg_mblock g) ltac:(lia)).
  split;nia.
Qed.
Let Geo:=tg_geometry_facts_hold.

Lemma tg_tpb_positive : 0<TPB.
Proof.
  unfold TPB,tg_tiles_per_batch,tg_row_tiles,tg_col_tiles;destruct (tg_out_positive s Shape) as [D0 [H0 W0]].
  pose proof (tgg_cols Geo);pose proof (tgg_trows Geo).
  assert (0<(tg_out_h s+tg_trows g-1)/tg_trows g) by (apply Nat.div_str_pos;lia).
  assert (0<(tg_out_w s+tg_cols g-1)/tg_cols g) by (apply Nat.div_str_pos;lia).
  apply Nat.mul_pos_pos;[apply Nat.mul_pos_pos|];lia.
Qed.
Lemma tg_mb_positive : 0<MB.
Proof. destruct (tgg_mblock Geo) as [M0 [_ [E _]]];pose proof (tgs_oc _ Shape);unfold OC in E;nia. Qed.

(** Coordinates of an output index: row [r = b*OC + oc] and position [j]. *)
Definition tg_out_row idx := idx/OP.
Definition tg_out_pos idx := idx mod OP.
Definition tg_out_channel idx := tg_out_row idx mod OC.
Definition tg_out_batch idx := tg_out_row idx/OC.
(** Tile and slot of an output. *)
Definition tg_out_cseg idx := tg_pos_w s (tg_out_pos idx)/tg_cols g.
Definition tg_out_rgroup idx := tg_pos_h s (tg_out_pos idx)/tg_trows g.
Definition tg_out_tile idx :=
  ((tg_out_batch idx*TPB+(tg_pos_d s (tg_out_pos idx)*tg_row_tiles s g+tg_out_rgroup idx)*tg_col_tiles s g+tg_out_cseg idx)*MB+
   tg_out_channel idx/tg_mblock g).
Definition tg_out_slot idx :=
  (tg_pos_h s (tg_out_pos idx) mod tg_trows g)*tg_cols g+tg_pos_w s (tg_out_pos idx) mod tg_cols g.
Definition tg_out_m idx := tg_out_channel idx mod tg_mblock g.
Definition tg_out_block idx := tg_out_tile idx mod grid.
Definition tg_out_count idx := tg_out_tile idx/grid.

(** ** Decomposition of a tile and a slot *)
Lemma tg_tile_decompose : forall t,
  t=((tg_tile_batch s g t*TPB+(tg_tile_plane s g t*tg_row_tiles s g+tg_tile_rgroup s g t)*tg_col_tiles s g+
      tg_tile_cseg s g t)*MB+tg_tile_mblock s g t) /\
  tg_tile_mblock s g t<MB /\ tg_tile_cseg s g t<tg_col_tiles s g /\ tg_tile_rgroup s g t<tg_row_tiles s g.
Proof.
  intros t;pose proof tg_tpb_positive as Tp;pose proof tg_mb_positive as Mp.
  unfold tg_tile_batch,tg_tile_plane,tg_tile_rgroup,tg_tile_cseg,tg_tile_mblock,tg_tile_rest;fold MB TPB.
  assert (Ct:0<tg_col_tiles s g) by (unfold TPB,tg_tiles_per_batch in Tp;nia).
  assert (Rt:0<tg_row_tiles s g) by (unfold TPB,tg_tiles_per_batch in Tp;nia).
  set (q:=t/MB);set (pt:=q mod TPB);set (u:=pt/tg_col_tiles s g).
  pose proof (Nat.div_mod t MB ltac:(lia)) as E1;fold q in E1.
  pose proof (Nat.div_mod q TPB ltac:(lia)) as E2;fold pt in E2.
  pose proof (Nat.div_mod pt (tg_col_tiles s g) ltac:(lia)) as E3;fold u in E3.
  pose proof (Nat.div_mod u (tg_row_tiles s g) ltac:(lia)) as E4.
  split;[|split;[apply Nat.mod_upper_bound;lia|split;apply Nat.mod_upper_bound;lia]].
  nia.
Qed.
Lemma tg_slot_active_facts : forall t n,tg_slot_activeb s g t n=true ->
  n/tg_cols g<tg_trows g /\ tg_tile_rgroup s g t*tg_trows g+n/tg_cols g<tg_out_h s /\
  tg_tile_cseg s g t*tg_cols g+n mod tg_cols g<tg_out_w s.
Proof.
  intros t n A;unfold tg_slot_activeb in A;repeat rewrite Bool.andb_true_iff in A;destruct A as [[A B] C].
  apply Nat.ltb_lt in A,B,C;tauto.
Qed.
Lemma tg_slot_plane_bound : forall t,t<tg_tiles s g rows -> tg_tile_plane s g t<tg_out_d s.
Proof.
  intros t T;unfold tg_tile_plane,tg_tile_rest;fold MB TPB.
  pose proof tg_tpb_positive;pose proof tg_mb_positive.
  assert (Ct:0<tg_col_tiles s g) by (unfold TPB,tg_tiles_per_batch in *;nia).
  assert (Rt:0<tg_row_tiles s g) by (unfold TPB,tg_tiles_per_batch in *;nia).
  apply Nat.Div0.div_lt_upper_bound,Nat.Div0.div_lt_upper_bound.
  assert (t/MB mod TPB<TPB) by (apply Nat.mod_upper_bound;lia).
  unfold TPB,tg_tiles_per_batch in *;nia.
Qed.
Lemma tg_slot_position_coordinates : forall t n,t<tg_tiles s g rows -> tg_slot_activeb s g t n=true ->
  let p:=tg_slot_position s g t n in
  p<OP /\ tg_pos_d s p=tg_tile_plane s g t /\ tg_pos_h s p=tg_tile_rgroup s g t*tg_trows g+n/tg_cols g /\
  tg_pos_w s p=tg_tile_cseg s g t*tg_cols g+n mod tg_cols g.
Proof.
  intros t n T A p;destruct (tg_slot_active_facts t n A) as [R [Hh Ww]].
  pose proof (tg_slot_plane_bound t T) as Pd;destruct (tg_out_positive s Shape) as [D0 [H0 W0]].
  unfold p,tg_slot_position,tg_pos_d,tg_pos_h,tg_pos_w,OP,tg_out_plane.
  set (pd:=tg_tile_plane s g t) in *;set (ph:=tg_tile_rgroup s g t*tg_trows g+n/tg_cols g) in *;
    set (pw:=tg_tile_cseg s g t*tg_cols g+n mod tg_cols g) in *.
  rewrite (tc_div_eq ((pd*tg_out_h s+ph)*tg_out_w s+pw) (tg_out_w s) (pd*tg_out_h s+ph) pw) by lia.
  rewrite (tc_mod_eq ((pd*tg_out_h s+ph)*tg_out_w s+pw) (tg_out_w s) (pd*tg_out_h s+ph) pw) by lia.
  rewrite (tc_div_eq (pd*tg_out_h s+ph) (tg_out_h s) pd ph) by lia.
  rewrite (tc_mod_eq (pd*tg_out_h s+ph) (tg_out_h s) pd ph) by lia.
  split;[|split;[reflexivity|split;reflexivity]].
  assert (pd*tg_out_h s+ph<tg_out_d s*tg_out_h s) by nia.
  nia.
Qed.

(** The outputs of a tile, and their coordinates. *)
Lemma tg_tile_outputs_member : forall t V idx v,
  In (idx,v) (tg_tile_outputs s g rows t V) ->
  exists m n,m<tg_mblock g /\ n<tg_slots g /\ tg_slot_activeb s g t n=true /\
  tg_tile_channel s g t m<OC /\ tg_tile_batch s g t*OC+tg_tile_channel s g t m<rows /\
  idx=tg_output_index s (tg_tile_batch s g t*OC+tg_tile_channel s g t m) (tg_slot_position s g t n) /\ v=V m n.
Proof.
  intros t V idx v Member;unfold tg_tile_outputs in Member.
  apply in_flat_map in Member as [m [Mm Member]];apply in_seq in Mm.
  apply in_flat_map in Member as [n [Nn Member]];apply in_seq in Nn.
  destruct (tg_slot_activeb s g t n && _ && Nat.ltb _ rows) eqn:Active;[|contradiction].
  apply Bool.andb_true_iff in Active as [Active Ar];apply Bool.andb_true_iff in Active as [An Ac].
  apply Nat.ltb_lt in Ar,Ac.
  destruct Member as [Same|[]];injection Same as <- <-.
  exists m,n;repeat split;try lia;assumption.
Qed.
Lemma tg_tile_channel_bound : forall t m,m<tg_mblock g -> tg_tile_channel s g t m<MB*tg_mblock g.
Proof.
  intros t m M;pose proof tg_mb_positive.
  unfold tg_tile_channel,tg_tile_mblock;pose proof (Nat.mod_upper_bound t MB ltac:(lia)) as Mb;fold MB in Mb|-*.
  nia.
Qed.
Lemma tg_tile_outputs_coordinates : forall t V idx v,
  t<tg_tiles s g rows -> In (idx,v) (tg_tile_outputs s g rows t V) ->
  idx<rows*OP /\ tg_out_tile idx=t /\ v=V (tg_out_m idx) (tg_out_slot idx).
Proof.
  intros t V idx v T Member.
  destruct (tg_tile_outputs_member t V idx v Member) as [m [n [M [N [A [Ch [Ar [Idx Val]]]]]]]].
  destruct (tg_slot_position_coordinates t n T A) as [Pp [Pd [Ph Pw]]].
  destruct (tg_slot_active_facts t n A) as [R [Hh Ww]].
  destruct (tg_tile_decompose t) as [Dt [Tm [Tc Tr]]].
  destruct (tgg_mblock Geo) as [M0 [_ [E _]]];pose proof (tgg_cols Geo) as C0;pose proof (tgg_trows Geo) as R0.
  set (b:=tg_tile_batch s g t) in *;set (oc:=tg_tile_channel s g t m) in *;set (p:=tg_slot_position s g t n) in *.
  assert (OP0:0<OP) by (unfold OP;exact (tg_out_plane_positive s Shape)).
  unfold tg_output_index in Idx;fold OP in Idx.
  assert (Row:tg_out_row idx=b*OC+oc) by (unfold tg_out_row;rewrite Idx;apply (tc_div_eq _ _ _ p);lia).
  assert (Pos:tg_out_pos idx=p) by (unfold tg_out_pos;rewrite Idx;apply (tc_mod_eq _ _ (b*OC+oc));lia).
  assert (Cn:tg_out_channel idx=oc) by (unfold tg_out_channel;rewrite Row;apply (tc_mod_eq _ _ b);lia).
  assert (Bt:tg_out_batch idx=b) by (unfold tg_out_batch;rewrite Row;apply (tc_div_eq _ _ _ oc);lia).
  assert (OcM:oc/tg_mblock g=tg_tile_mblock s g t /\ oc mod tg_mblock g=m).
  { unfold oc,tg_tile_channel;split;[apply (tc_div_eq _ _ _ m)|apply (tc_mod_eq _ _ (tg_tile_mblock s g t))];lia. }
  assert (Cs:tg_out_cseg idx=tg_tile_cseg s g t).
  { unfold tg_out_cseg;rewrite Pos,Pw;apply (tc_div_eq _ _ _ (n mod tg_cols g));[apply Nat.mod_upper_bound;lia|lia]. }
  assert (Rg:tg_out_rgroup idx=tg_tile_rgroup s g t) by (unfold tg_out_rgroup;rewrite Pos,Ph;apply (tc_div_eq _ _ _ (n/tg_cols g));lia).
  split;[rewrite Idx;nia|split].
  - unfold tg_out_tile;rewrite Cs,Rg,Bt,Cn,Pos,Pd,(proj1 OcM);symmetry;exact Dt.
  - rewrite Val;unfold tg_out_m,tg_out_slot;rewrite Cn,(proj2 OcM),Pos,Ph,Pw.
    f_equal.
    rewrite (tc_mod_eq (tg_tile_rgroup s g t*tg_trows g+n/tg_cols g) (tg_trows g) (tg_tile_rgroup s g t) (n/tg_cols g)) by lia.
    rewrite (tc_mod_eq (tg_tile_cseg s g t*tg_cols g+n mod tg_cols g) (tg_cols g) (tg_tile_cseg s g t) (n mod tg_cols g))
      by (try apply Nat.mod_upper_bound;lia).
    pose proof (Nat.div_mod n (tg_cols g) ltac:(lia));lia.
Qed.
Lemma tg_tile_outputs_nodup : forall t V,t<tg_tiles s g rows -> NoDup (map fst (tg_tile_outputs s g rows t V)).
Proof.
  intros t V T.
  assert (Key:forall m m' n n',m<tg_mblock g -> m'<tg_mblock g -> n<tg_slots g -> n'<tg_slots g ->
    tg_slot_activeb s g t n=true -> tg_slot_activeb s g t n'=true ->
    tg_output_index s (tg_tile_batch s g t*OC+tg_tile_channel s g t m) (tg_slot_position s g t n)=
    tg_output_index s (tg_tile_batch s g t*OC+tg_tile_channel s g t m') (tg_slot_position s g t n') -> m=m' /\ n=n').
  { intros m m' n n' M M' N N' A A' Same.
    destruct (tg_slot_position_coordinates t n T A) as [P [_ [Ph Pw]]].
    destruct (tg_slot_position_coordinates t n' T A') as [P' [_ [Ph' Pw']]].
    destruct (tg_slot_active_facts t n A) as [R _];destruct (tg_slot_active_facts t n' A') as [R' _].
    pose proof (tgg_cols Geo) as C0.
    unfold tg_output_index in Same;fold OP in Same.
    assert (D:=f_equal (fun i=>i/OP) Same);assert (Mo:=f_equal (fun i=>i mod OP) Same);cbn beta in D,Mo.
    set (p:=tg_slot_position s g t n) in *;set (p':=tg_slot_position s g t n') in *.
    rewrite (tc_div_eq _ OP (tg_tile_batch s g t*OC+tg_tile_channel s g t m) p),(tc_div_eq _ OP (tg_tile_batch s g t*OC+tg_tile_channel s g t m') p') in D by lia.
    rewrite (tc_mod_eq _ OP (tg_tile_batch s g t*OC+tg_tile_channel s g t m) p),(tc_mod_eq _ OP (tg_tile_batch s g t*OC+tg_tile_channel s g t m') p') in Mo by lia.
    subst p';split;[unfold tg_tile_channel in D;lia|].
    rewrite Mo in Ph,Pw.
    rewrite Ph in Ph';rewrite Pw in Pw'.
    assert (n/tg_cols g=n'/tg_cols g) by lia.
    assert (n mod tg_cols g=n' mod tg_cols g) by lia.
    pose proof (Nat.div_mod n (tg_cols g) ltac:(lia));pose proof (Nat.div_mod n' (tg_cols g) ltac:(lia));nia. }
  unfold tg_tile_outputs.
  set (b:=tg_tile_batch s g t).
  set (inner:=fun m=>flat_map (fun n=>
    if tg_slot_activeb s g t n && Nat.ltb (tg_tile_channel s g t m) (tg_out_channels s) &&
      Nat.ltb (b*tg_out_channels s+tg_tile_channel s g t m) rows
    then [(tg_output_index s (b*tg_out_channels s+tg_tile_channel s g t m) (tg_slot_position s g t n),V m n)] else [])
    (seq 0 (tg_slots g))).
  assert (InnerMember:forall m idx,In idx (map fst (inner m)) -> exists n,n<tg_slots g /\ tg_slot_activeb s g t n=true /\
    idx=tg_output_index s (b*OC+tg_tile_channel s g t m) (tg_slot_position s g t n)).
  { intros m idx Member;apply in_map_iff in Member as [[i v] [E Member]];cbn in E;subst i.
    unfold inner in Member;apply in_flat_map in Member as [n [N Member]];apply in_seq in N.
    destruct (_ && _ && _) eqn:A;[|contradiction];apply Bool.andb_true_iff in A as [A _];apply Bool.andb_true_iff in A as [A _].
    destruct Member as [Same|[]];injection Same as <- _;exists n;split;[lia|split;[exact A|reflexivity]]. }
  assert (InnerNodup:forall m,m<tg_mblock g -> NoDup (map fst (inner m))).
  { intros m M;unfold inner.
    assert (Gen:forall ns,NoDup ns -> (forall n,In n ns -> n<tg_slots g) -> NoDup (map fst (flat_map (fun n=>
      if tg_slot_activeb s g t n && Nat.ltb (tg_tile_channel s g t m) (tg_out_channels s) &&
        Nat.ltb (b*tg_out_channels s+tg_tile_channel s g t m) rows
      then [(tg_output_index s (b*tg_out_channels s+tg_tile_channel s g t m) (tg_slot_position s g t n),V m n)] else []) ns))).
    { induction ns as [|n ns IH];intros Nd Bnd;[constructor|].
      inversion Nd as [|? ? NotIn Nd'];subst;cbn [flat_map];rewrite map_app.
      destruct (tg_slot_activeb s g t n && _ && _) eqn:A;cbn [map app];[|apply IH;[exact Nd'|intros;apply Bnd;right;assumption]].
      constructor;[|apply IH;[exact Nd'|intros;apply Bnd;right;assumption]].
      intros Member;apply in_map_iff in Member as [[idx v] [E Member]];cbn in E;subst idx.
      apply in_flat_map in Member as [n' [N' Member]].
      destruct (tg_slot_activeb s g t n' && _ && _) eqn:A';[|contradiction].
      destruct Member as [Same|[]];injection Same as Same _.
      apply Bool.andb_true_iff in A as [A _];apply Bool.andb_true_iff in A' as [A' _].
      apply Bool.andb_true_iff in A as [A _];apply Bool.andb_true_iff in A' as [A' _].
      destruct (Key m m n' n M M (Bnd n' (or_intror N')) (Bnd n (or_introl eq_refl)) A' A ltac:(exact Same)) as [_ E].
      subst n';contradiction. }
    apply Gen;[apply seq_NoDup|intros n N;apply in_seq in N;lia]. }
  assert (Gen:forall ms,NoDup ms -> (forall m,In m ms -> m<tg_mblock g) -> NoDup (map fst (flat_map inner ms))).
  { induction ms as [|m ms IH];intros Nd Bnd;[constructor|].
    inversion Nd as [|? ? NotIn Nd'];subst.
    cbn [flat_map];rewrite map_app;apply NoDup_app.
    - apply InnerNodup,Bnd;left;reflexivity.
    - apply IH;[exact Nd'|intros;apply Bnd;right;assumption].
    - intros idx Here There.
      destruct (InnerMember m idx Here) as [n [N [A E1]]].
      apply tg_in_fst_flat_map in There as [m' [M' There]].
      destruct (InnerMember m' idx There) as [n' [N' [A' E2]]].
      rewrite E1 in E2.
      destruct (Key m m' n n' (Bnd m (or_introl eq_refl)) (Bnd m' (or_intror M')) N N' A A' E2) as [E _].
      subst m';contradiction. }
  apply Gen;[apply seq_NoDup|intros m M;apply in_seq in M;lia].
Qed.

(** Every active output belongs to a tile and is published by it. *)
Lemma tg_tile_outputs_complete : forall idx V,idx<rows*OP ->
  tg_out_tile idx<tg_tiles s g rows /\
  In (idx,V (tg_out_m idx) (tg_out_slot idx)) (tg_tile_outputs s g rows (tg_out_tile idx) V).
Proof.
  intros idx V Bound.
  pose proof tg_tpb_positive as Tp;pose proof tg_mb_positive as Mp.
  destruct (tgg_mblock Geo) as [M0 [_ [E _]]];pose proof (tgg_cols Geo) as C0;pose proof (tgg_trows Geo) as R0;
    pose proof (tgg_slots Geo) as Sl.
  destruct (tg_out_positive s Shape) as [D0 [H0 W0]].
  assert (OP0:0<OP) by (unfold OP;exact (tg_out_plane_positive s Shape)).
  assert (OC0:0<OC) by (unfold OC;pose proof (tgs_oc _ Shape);lia).
  set (r:=tg_out_row idx);set (j:=tg_out_pos idx).
  assert (Idx:idx=r*OP+j) by (unfold r,j,tg_out_row,tg_out_pos;pose proof (Nat.div_mod idx OP ltac:(lia));lia).
  assert (Jl:j<OP) by (unfold j,tg_out_pos;apply Nat.mod_upper_bound;lia).
  assert (Rl:r<rows) by (unfold r,tg_out_row;apply Nat.Div0.div_lt_upper_bound;lia).
  set (b:=tg_out_batch idx);set (oc:=tg_out_channel idx).
  assert (Rd:r=b*OC+oc) by (unfold b,oc,tg_out_batch,tg_out_channel;fold r;pose proof (Nat.div_mod r OC ltac:(lia));lia).
  assert (Ocl:oc<OC) by (unfold oc,tg_out_channel;apply Nat.mod_upper_bound;lia).
  set (mb:=oc/tg_mblock g);set (m:=tg_out_m idx).
  assert (Od:oc=mb*tg_mblock g+m) by (unfold mb,m,tg_out_m;fold oc;pose proof (Nat.div_mod oc (tg_mblock g) ltac:(lia));lia).
  assert (Ml:m<tg_mblock g) by (unfold m,tg_out_m;apply Nat.mod_upper_bound;lia).
  assert (Mbl:mb<MB) by (unfold mb;apply Nat.Div0.div_lt_upper_bound;nia).
  destruct (tg_pos_ranges s Shape j Jl) as [Pd [Ph Pw]].
  set (pd:=tg_pos_d s j) in *;set (ph:=tg_pos_h s j) in *;set (pw:=tg_pos_w s j) in *.
  assert (Jd:j=(pd*tg_out_h s+ph)*tg_out_w s+pw).
  { unfold pd,ph,pw,tg_pos_d,tg_pos_h,tg_pos_w.
    pose proof (Nat.div_mod j (tg_out_w s) ltac:(lia));pose proof (Nat.div_mod (j/tg_out_w s) (tg_out_h s) ltac:(lia));nia. }
  set (cs:=tg_out_cseg idx);set (rg:=tg_out_rgroup idx).
  assert (Cs:cs=pw/tg_cols g) by reflexivity;assert (Rg:rg=ph/tg_trows g) by reflexivity.
  assert (Csl:cs<tg_col_tiles s g).
  { rewrite Cs;unfold tg_col_tiles;apply Nat.Div0.div_lt_upper_bound.
    pose proof (Nat.div_mod (tg_out_w s+tg_cols g-1) (tg_cols g) ltac:(lia)).
    pose proof (Nat.mod_upper_bound (tg_out_w s+tg_cols g-1) (tg_cols g) ltac:(lia));nia. }
  assert (Rgl:rg<tg_row_tiles s g).
  { rewrite Rg;unfold tg_row_tiles;apply Nat.Div0.div_lt_upper_bound.
    pose proof (Nat.div_mod (tg_out_h s+tg_trows g-1) (tg_trows g) ltac:(lia)).
    pose proof (Nat.mod_upper_bound (tg_out_h s+tg_trows g-1) (tg_trows g) ltac:(lia));nia. }
  set (pt:=(pd*tg_row_tiles s g+rg)*tg_col_tiles s g+cs).
  assert (Ptl:pt<TPB).
  { unfold pt,TPB,tg_tiles_per_batch.
    assert (A1:pd*tg_row_tiles s g+rg<tg_out_d s*tg_row_tiles s g)
      by (assert ((pd+1)*tg_row_tiles s g<=tg_out_d s*tg_row_tiles s g) by (apply Nat.mul_le_mono_r;lia);nia).
    assert ((pd*tg_row_tiles s g+rg+1)*tg_col_tiles s g<=tg_out_d s*tg_row_tiles s g*tg_col_tiles s g)
      by (apply Nat.mul_le_mono_r;lia).
    nia. }
  assert (Tile:tg_out_tile idx=(b*TPB+pt)*MB+mb) by (unfold tg_out_tile;fold b oc cs rg;change (tg_pos_d s (tg_out_pos idx)) with pd;unfold pt,mb;lia).
  assert (Bl:b<tg_active_batches s rows).
  { unfold tg_active_batches;fold OC;apply (Nat.lt_le_trans _ ((r+OC)/OC));
      [rewrite (tc_div_eq (r+OC) OC (b+1) oc) by lia;lia|apply Nat.Div0.div_le_mono;lia]. }
  split;[rewrite Tile;unfold tg_tiles;fold MB TPB;
    assert (B1:b*TPB+pt<tg_active_batches s rows*TPB) by (assert ((b+1)*TPB<=tg_active_batches s rows*TPB) by (apply Nat.mul_le_mono_r;lia);nia);
    assert ((b*TPB+pt+1)*MB<=tg_active_batches s rows*TPB*MB) by (apply Nat.mul_le_mono_r;lia);nia|].
  set (t:=tg_out_tile idx) in *.
  assert (TMb:tg_tile_mblock s g t=mb) by (unfold tg_tile_mblock;fold MB;rewrite Tile;apply (tc_mod_eq _ _ (b*TPB+pt));lia).
  assert (TRest:tg_tile_rest s g t=b*TPB+pt) by (unfold tg_tile_rest;fold MB;rewrite Tile;apply (tc_div_eq _ _ _ mb);lia).
  assert (TB:tg_tile_batch s g t=b) by (unfold tg_tile_batch;fold TPB;rewrite TRest;apply (tc_div_eq _ _ _ pt);lia).
  assert (TPt:tg_tile_rest s g t mod TPB=pt) by (rewrite TRest;apply (tc_mod_eq _ _ b);lia).
  assert (TCs:tg_tile_cseg s g t=cs).
  { unfold tg_tile_cseg;fold TPB;rewrite TPt;unfold pt;apply (tc_mod_eq _ _ (pd*tg_row_tiles s g+rg));lia. }
  assert (TU:(tg_tile_rest s g t mod TPB)/tg_col_tiles s g=pd*tg_row_tiles s g+rg)
    by (rewrite TPt;unfold pt;apply (tc_div_eq _ _ _ cs);lia).
  assert (TRg:tg_tile_rgroup s g t=rg) by (unfold tg_tile_rgroup;fold TPB;rewrite TU;apply (tc_mod_eq _ _ pd);lia).
  assert (TPd:tg_tile_plane s g t=pd) by (unfold tg_tile_plane;fold TPB;rewrite TU;apply (tc_div_eq _ _ _ rg);lia).
  set (n:=tg_out_slot idx).
  assert (Nd:n=(ph mod tg_trows g)*tg_cols g+pw mod tg_cols g) by reflexivity.
  assert (Nc:n/tg_cols g=ph mod tg_trows g /\ n mod tg_cols g=pw mod tg_cols g).
  { rewrite Nd;split;[apply (tc_div_eq _ _ _ (pw mod tg_cols g))|apply (tc_mod_eq _ _ (ph mod tg_trows g))];
      try (apply Nat.mod_upper_bound;lia);lia. }
  assert (PhD:ph=rg*tg_trows g+ph mod tg_trows g) by (rewrite Rg;pose proof (Nat.div_mod ph (tg_trows g) ltac:(lia));lia).
  assert (PwD:pw=cs*tg_cols g+pw mod tg_cols g) by (rewrite Cs;pose proof (Nat.div_mod pw (tg_cols g) ltac:(lia));lia).
  assert (Nl:n<tg_slots g).
  { rewrite Nd;pose proof (Nat.mod_upper_bound ph (tg_trows g) ltac:(lia));pose proof (Nat.mod_upper_bound pw (tg_cols g) ltac:(lia));nia. }
  assert (Active:tg_slot_activeb s g t n=true).
  { unfold tg_slot_activeb;rewrite TRg,TCs,(proj1 Nc),(proj2 Nc).
    pose proof (Nat.mod_upper_bound ph (tg_trows g) ltac:(lia)).
    apply Bool.andb_true_iff;split;[apply Bool.andb_true_iff;split|];apply Nat.ltb_lt;lia. }
  assert (Pos:tg_slot_position s g t n=j).
  { unfold tg_slot_position;rewrite TPd,TRg,TCs,(proj1 Nc),(proj2 Nc);rewrite Jd;f_equal;[f_equal;lia|lia]. }
  assert (Ch:tg_tile_channel s g t m=oc) by (unfold tg_tile_channel;rewrite TMb;lia).
  unfold tg_tile_outputs;rewrite TB.
  apply in_flat_map;exists m;split;[apply in_seq;lia|].
  apply in_flat_map;exists n;split;[apply in_seq;lia|].
  rewrite Active,Ch,Pos;fold OC.
  replace (b*OC+oc) with r by lia.
  apply Nat.ltb_lt in Rl as Rl';rewrite Rl';apply Nat.ltb_lt in Ocl as Ocl';rewrite Ocl';cbn [andb].
  left;f_equal;unfold tg_output_index;fold OP;lia.
Qed.

(** ** Reachable states *)
Record tg_run_inv (state:tg_state) : Prop := {
  tgi_outside:forall bid,~bid<grid -> tg_progress state bid=0;
  tgi_bound:forall bid,bid<grid -> tg_progress state bid<=tg_block_count s g rows grid bid;
  tgi_nodup:NoDup (map fst (tg_log state));
  tgi_sound:forall idx v,In (idx,v) (tg_log state) -> idx<rows*OP /\
    tg_out_count idx<tg_progress state (tg_out_block idx) /\
    exists V,tg_tile_values native s g rows w x e (tg_out_tile idx) V /\ v=V (tg_out_m idx) (tg_out_slot idx);
  tgi_complete:forall idx,idx<rows*OP -> tg_out_count idx<tg_progress state (tg_out_block idx) ->
    exists v,In (idx,v) (tg_log state)}.
Lemma tg_initial_inv : tg_run_inv tg_initial.
Proof. constructor;cbn;intros;try lia;try constructor;try contradiction. Qed.

Lemma tg_block_tile_block : forall bid c,bid<grid -> (tc_block_tile grid bid c) mod grid=bid /\ (tc_block_tile grid bid c)/grid=c.
Proof. intros bid c B;unfold tc_block_tile;split;[apply (tc_mod_eq _ _ c bid)|apply (tc_div_eq _ _ c bid)];lia. Qed.
Lemma tg_block_count_bound : forall bid c,bid<grid -> tc_block_tile grid bid c<tg_tiles s g rows -> c<tg_block_count s g rows grid bid.
Proof.
  intros bid c B T;unfold tg_block_count,tc_block_tile in *.
  destruct (Nat.ltb_spec bid (tg_tiles s g rows));[|lia].
  apply (Nat.lt_le_trans _ ((c*grid+grid)/grid));[rewrite (Nat.div_add_l c grid grid) by lia;rewrite Nat.div_same by lia;lia|].
  apply Nat.Div0.div_le_mono;lia.
Qed.
Lemma tg_out_block_bound : forall idx,tg_out_block idx<grid.
Proof. intros;apply Nat.mod_upper_bound;lia. Qed.
Lemma tg_out_tile_decomposition : forall idx,tc_block_tile grid (tg_out_block idx) (tg_out_count idx)=tg_out_tile idx.
Proof. intros;unfold tc_block_tile,tg_out_block,tg_out_count;pose proof (Nat.div_mod (tg_out_tile idx) grid ltac:(lia));lia. Qed.

Theorem tg_step_inv : forall action state next,tg_run_inv state ->
  tg_step native s g rows grid w x e action state next -> tg_run_inv next.
Proof.
  intros action state next Inv Step;destruct Step as [bid state V B t Tile Values].
  set (c:=tg_progress state bid) in *.
  destruct (tg_block_tile_block bid c B) as [TB TC];fold t in TB,TC.
  assert (CB:c<tg_block_count s g rows grid bid) by (apply tg_block_count_bound;assumption).
  assert (Prog:forall bid',tg_set_progress (tg_progress state) bid (S c) bid'=
    if Nat.eqb bid' bid then S c else tg_progress state bid') by reflexivity.
  constructor;cbn [tg_progress tg_log].
  - intros bid' Out;rewrite Prog;destruct (Nat.eqb_spec bid' bid) as [E|N];[rewrite E in Out;contradiction|apply (tgi_outside _ Inv);assumption].
  - intros bid' B';rewrite Prog;destruct (Nat.eqb_spec bid' bid) as [E|N];[rewrite E;lia|apply (tgi_bound _ Inv);assumption].
  - rewrite map_app,map_rev;apply NoDup_app.
    + apply NoDup_rev,tg_tile_outputs_nodup,Tile.
    + apply (tgi_nodup _ Inv).
    + intros idx Fresh Old.
      apply in_rev in Fresh;apply in_map_iff in Fresh as [[i v] [E Fresh]];cbn in E;subst i.
      apply in_map_iff in Old as [[i v'] [E Old]];cbn in E;subst i.
      destruct (tg_tile_outputs_coordinates t V idx v Tile Fresh) as [_ [OT _]].
      destruct (tgi_sound _ Inv idx v' Old) as [_ [Count _]].
      unfold tg_out_block,tg_out_count in Count;rewrite OT,TB,TC in Count;lia.
  - intros idx v Member;apply in_app_or in Member as [Fresh|Old].
    + apply in_rev in Fresh.
      destruct (tg_tile_outputs_coordinates t V idx v Tile Fresh) as [Bound [OT Val]].
      split;[exact Bound|split].
      * rewrite Prog;unfold tg_out_block,tg_out_count;rewrite OT,TB,TC,Nat.eqb_refl;lia.
      * exists V;rewrite OT;split;[exact Values|exact Val].
    + destruct (tgi_sound _ Inv idx v Old) as [Bound [Count Rel]];split;[exact Bound|split;[|exact Rel]].
      rewrite Prog;destruct (Nat.eqb_spec (tg_out_block idx) bid) as [E|N];[|exact Count].
      rewrite E in Count;fold c in Count;lia.
  - intros idx Bound Count;rewrite Prog in Count.
    destruct (Nat.eqb_spec (tg_out_block idx) bid) as [E|N].
    + destruct (Nat.eq_dec (tg_out_count idx) c) as [Same|Other].
      * destruct (tg_tile_outputs_complete idx V Bound) as [_ Member].
        assert (OT:tg_out_tile idx=t) by (rewrite <-tg_out_tile_decomposition,E,Same;reflexivity).
        rewrite OT in Member;exists (V (tg_out_m idx) (tg_out_slot idx));apply in_or_app;left;apply (proj1 (in_rev _ _)),Member.
      * destruct (tgi_complete _ Inv idx Bound) as [v Old];[rewrite E;fold c;lia|].
        exists v;apply in_or_app;right;exact Old.
    + destruct (tgi_complete _ Inv idx Bound Count) as [v Old];exists v;apply in_or_app;right;exact Old.
Qed.
Theorem tg_run_inv_preserved : forall actions state final,tg_run_inv state ->
  tg_run native s g rows grid w x e actions state final -> tg_run_inv final.
Proof. intros actions state final Inv Run;induction Run;[exact Inv|apply IHRun;eapply tg_step_inv;eassumption]. Qed.

(** A finished state publishes every active output exactly once. *)
Theorem tg_finished_permutation : forall state,tg_run_inv state -> tg_finished s g rows grid state ->
  Permutation (map fst (tg_log state)) (seq 0 (rows*OP)).
Proof.
  intros state Inv Done;apply NoDup_Permutation;[apply (tgi_nodup _ Inv)|apply seq_NoDup|].
  intros idx;split.
  - intros Member;apply in_map_iff in Member as [[i v] [E Member]];cbn in E;subst i.
    destruct (tgi_sound _ Inv idx v Member) as [Bound _];apply in_seq;lia.
  - intros Member;apply in_seq in Member as [_ Bound];cbn in Bound.
    destruct (tg_tile_outputs_complete idx (fun _ _=>0%Z) Bound) as [Tile _].
    rewrite <-tg_out_tile_decomposition in Tile.
    pose proof (tg_block_count_bound _ _ (tg_out_block_bound idx) Tile) as CB.
    rewrite <-(Done (tg_out_block idx) (tg_out_block_bound idx)) in CB.
    destruct (tgi_complete _ Inv idx Bound CB) as [v Member];apply in_map_iff;exists (idx,v);split;[reflexivity|exact Member].
Qed.

(** ** Progress under the device premises *)
(** The device premises of an admissible TF32 m16n8k8 profile (#561). *)
Variable params:mma_tf32_parameters.
Hypothesis Admissible:tc_profile_admissible params.
Hypothesis Conforming:mma_tf32_numerical_conformance params native.
Hypothesis Responds:mma_tf32_native_responds_at params native.
Hypothesis WeightsValid:tc_words_valid w.
Hypothesis InputsValid:tc_words_valid x.

Theorem tg_values_exist : forall t,exists V,tg_tile_values native s g rows w x e t V.
Proof.
  intros t;unfold tg_tile_values.
  destruct (tg_guardb s g w x t) eqn:Guard.
  - destruct (tc_finite_choice (fun m n v=>tg_slot_activeb s g t n=true -> tg_tile_channel s g t m<OC ->
      tg_native_chain native s g w x t (16*(tg_tile_channel s g t m/16)) (8*(n/8)) (tg_tile_channel s g t m mod 16) (n mod 8)
        (seq 0 (tg_steps s)) 0%Z v) (tg_mblock g) (tg_slots g)) as [V HV].
    + intros m n M N.
      destruct (tg_slot_activeb s g t n) eqn:A;[|exists 0%Z;intros Abs;discriminate].
      set (oc:=tg_tile_channel s g t m).
      destruct (Nat.ltb_spec oc OC) as [Ch|Ch];[|exists 0%Z;intros _ Abs;lia].
      destruct (tg_guarded_output_exists_at s g w x t (16*(oc/16)) (8*(n/8)) (oc mod 16) (n mod 8) ShapeValid WeightsValid
        InputsValid Guard ltac:(apply Nat.mod_upper_bound;lia) ltac:(apply Nat.mod_upper_bound;lia)
        ltac:(pose proof (Nat.div_mod oc 16 ltac:(lia));unfold OC in Ch;lia)
        ltac:(pose proof (Nat.div_mod n 8 ltac:(lia));lia)
        ltac:(replace (8*(n/8)+n mod 8) with n by (pose proof (Nat.div_mod n 8 ltac:(lia));lia);exact A) (tgg_cols Geo)
        ltac:(replace (16*(oc/16)+oc mod 16) with oc by (pose proof (Nat.div_mod oc 16 ltac:(lia));lia);
          intros k K;apply (tg_guard_channel_weights s g w x t m k Guard M);[exact Ch|exact K])
        params Admissible native Conforming Responds) as [v Chain].
      exists v;intros;exact Chain.
    + exists (fun m n=>tg_epilogue s e (tg_tile_channel s g t m) (V m n));intros m n M N A Ac Ar;exists (V m n);split;[apply HV;assumption|reflexivity].
  - exists (fun m n=>tg_source_value s w x e (tg_tile_batch s g t) (tg_tile_channel s g t m) (tg_slot_position s g t n)).
    intros;reflexivity.
Qed.

Lemma tg_count_tile : forall bid c,bid<grid -> c<tg_block_count s g rows grid bid -> tc_block_tile grid bid c<tg_tiles s g rows.
Proof.
  intros bid c B C;unfold tg_block_count,tc_block_tile in *.
  destruct (Nat.ltb_spec bid (tg_tiles s g rows)) as [T|T];[|lia].
  assert (c*grid<=tg_tiles s g rows-bid+grid-1-grid).
  { assert (c+1<=(tg_tiles s g rows-bid+grid-1)/grid) by lia.
    assert ((c+1)*grid<=(tg_tiles s g rows-bid+grid-1)/grid*grid) by (apply Nat.mul_le_mono_r;lia).
    pose proof (Nat.div_mod (tg_tiles s g rows-bid+grid-1) grid ltac:(lia)).
    pose proof (Nat.mod_upper_bound (tg_tiles s g rows-bid+grid-1) grid ltac:(lia));nia. }
  lia.
Qed.
Theorem tg_maximal_finished : forall state,tg_run_inv state ->
  (forall action next,~tg_step native s g rows grid w x e action state next) -> tg_finished s g rows grid state.
Proof.
  intros state Inv Stuck bid B.
  destruct (Nat.eq_dec (tg_progress state bid) (tg_block_count s g rows grid bid)) as [E|N];[exact E|exfalso].
  pose proof (tgi_bound _ Inv bid B) as Bound.
  assert (Less:tg_progress state bid<tg_block_count s g rows grid bid) by lia.
  destruct (tg_values_exist (tc_block_tile grid bid (tg_progress state bid))) as [V Values].
  apply (Stuck bid _ (TgStep native s g rows grid w x e bid state V B (tg_count_tile bid _ B Less) Values)).
Qed.

Definition tg_work state := tg_nsum grid (fun bid=>tg_block_count s g rows grid bid-tg_progress state bid).
Lemma tg_step_work : forall action state next,tg_run_inv state ->
  tg_step native s g rows grid w x e action state next -> tg_work next<tg_work state.
Proof.
  intros action state next Inv Step;destruct Step as [bid state V B t Tile Values];unfold tg_work;cbn [tg_progress].
  pose proof (tg_block_count_bound bid _ B Tile) as CB.
  apply (tg_nsum_lt grid _ _ bid);[|exact B|].
  - intros bid' B';unfold tg_set_progress;destruct (Nat.eqb_spec bid' bid) as [->|N1];lia.
  - unfold tg_set_progress;rewrite Nat.eqb_refl;lia.
Qed.
Theorem tg_finished_run_exists : forall state,tg_run_inv state ->
  exists actions final,tg_run native s g rows grid w x e actions state final /\ tg_finished s g rows grid final.
Proof.
  intros state Inv.
  remember (tg_work state) as k eqn:Work;revert state Inv Work.
  induction k as [k IH] using (well_founded_induction lt_wf);intros state Inv Work.
  destruct (tc_all_or_open (fun bid _=>tg_progress state bid=tg_block_count s g rows grid bid) grid 1
    (fun bid _=>Nat.eq_dec _ _)) as [All|[bid [z [B [Z Open]]]]].
  - exists [],state;split;[constructor|intros bid B;exact (All bid 0 B ltac:(lia))].
  - pose proof (tgi_bound _ Inv bid B) as Bound.
    assert (Less:tg_progress state bid<tg_block_count s g rows grid bid) by lia.
    destruct (tg_values_exist (tc_block_tile grid bid (tg_progress state bid))) as [V Values].
    pose proof (TgStep native s g rows grid w x e bid state V B (tg_count_tile bid _ B Less) Values) as Step.
    set (next:={|tg_progress:=tg_set_progress (tg_progress state) bid (S (tg_progress state bid));
      tg_log:=rev (tg_tile_outputs s g rows (tc_block_tile grid bid (tg_progress state bid)) V)++tg_log state|}) in Step.
    destruct (IH (tg_work next) ltac:(rewrite Work;exact (tg_step_work _ _ _ Inv Step)) next
      (tg_step_inv _ _ _ Inv Step) eq_refl) as [actions [final [Run Finished]]].
    exists (bid::actions),final;split;[econstructor;[exact Step|exact Run]|exact Finished].
Qed.
End Runs.

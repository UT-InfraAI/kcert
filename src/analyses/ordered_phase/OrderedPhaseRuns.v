(** Runs of the exact phase-convolution machine (#453). Every reachable state publishes each output
    at most once, with its phase chain; a finished state publishes every active output; every
    maximal run is finished and a finished run exists. The tiles partition the outputs: an
    output's tile is its channel block, batch, phase class, phase-domain plane, row group and
    column segment, and its slot is its position in the tile's phase-domain rectangle. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Arith.Arith Lia Sorting.Permutation.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction OrderedPhaseConv.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaRuns.
From Kcert.Analyses.tf32conv Require Import Tf32ConvRuns.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseShape.
From Kcert.Analyses.ordered_phase Require Import OrderedPhaseShape.
Import ListNotations.
Open Scope nat_scope.

Section Runs.
Variable s:xq_shape.
Variable g:xq_geometry.
Variables rows grid:nat.
Variables W X:nat->Z.
Hypothesis ShapeValid:xq_shape_validb s=true.
Hypothesis GeometryValid:xq_geometry_validb s g=true.
Hypothesis GridPositive:0<grid.
Let Shape:=xq_shape_validb_facts s ShapeValid.
Let q:=xq_group s.
Let OC:=xq_oc s.
Let OP:=xq_out_plane s.
Let MB:=xq_mblocks s g.
Let TPB:=xq_tiles_per_batch s g.
Let PH:=xq_phases s.
Let CT:=xq_col_tiles s g.
Let RT:=xq_row_tiles s g.
Let SD:=tq_step_d q.
Let SH:=tq_step_h q.
Let SW:=tq_step_w q.
Let C:=xg_cols g.
Let TR:=xg_trows g.
Let MBK:=xg_mblock g.

Record xq_geometry_facts : Prop := {
  xqg_mblock:0<MBK /\ xq_ocg s mod MBK=0 /\ OC=MB*MBK;
  xqg_cols:0<C;
  xqg_trows:0<TR}.
Lemma xq_geometry_facts_hold : xq_geometry_facts.
Proof.
  unfold xq_geometry_validb in GeometryValid;repeat rewrite Bool.andb_true_iff in GeometryValid.
  destruct GeometryValid as [[[M0 Mdiv] C0] T0].
  apply Nat.ltb_lt in M0,C0,T0;apply Nat.eqb_eq in Mdiv.
  constructor;try (unfold C,TR;lia).
  split;[unfold MBK;lia|split;[exact Mdiv|]].
  apply Nat.Div0.mod_divides in Mdiv as [c Ocg].
  unfold OC,MB,MBK,xq_mblocks,xq_oc;rewrite Ocg.
  replace (xq_groups s*(xg_mblock g*c)) with ((xq_groups s*c)*xg_mblock g) by ring.
  rewrite Nat.div_mul by lia;ring.
Qed.
Let Geo:=xq_geometry_facts_hold.

Lemma xq_axis_q_positive : forall out step,0<out -> 0<step -> 0<(out+step-1)/step.
Proof. intros out step O S;apply Nat.div_str_pos;lia. Qed.
Lemma xq_ph_positive : 0<PH.
Proof.
  unfold PH,xq_phases,tq_phases.
  destruct (xqs_d _ Shape) as [_ _ Sd0 _ _];destruct (xqs_h _ Shape) as [_ _ Sh0 _ _];destruct (xqs_w _ Shape) as [_ _ Sw0 _ _].
  repeat apply Nat.mul_pos_pos;lia.
Qed.
Lemma xq_ct_positive : 0<CT.
Proof.
  unfold CT,xq_col_tiles,xq_qw;destruct (xqs_w _ Shape) as [_ _ Sw0 _ Ow0];pose proof (xqg_cols Geo).
  pose proof (xq_axis_q_positive _ _ Ow0 Sw0);apply Nat.div_str_pos;unfold C in *;lia.
Qed.
Lemma xq_rt_positive : 0<RT.
Proof.
  unfold RT,xq_row_tiles,xq_qh;destruct (xqs_h _ Shape) as [_ _ Sh0 _ Oh0];pose proof (xqg_trows Geo).
  pose proof (xq_axis_q_positive _ _ Oh0 Sh0);apply Nat.div_str_pos;unfold TR in *;lia.
Qed.
Lemma xq_qd_positive : 0<xq_qd s.
Proof. unfold xq_qd;destruct (xqs_d _ Shape) as [_ _ Sd0 _ Od0];apply xq_axis_q_positive;lia. Qed.
Lemma xq_tpb_positive : 0<TPB.
Proof.
  unfold TPB,xq_tiles_per_batch;fold RT CT PH;pose proof xq_qd_positive;pose proof xq_rt_positive;
    pose proof xq_ct_positive;pose proof xq_ph_positive.
  apply Nat.mul_pos_pos;[apply Nat.mul_pos_pos;[apply Nat.mul_pos_pos|]|];assumption.
Qed.
Lemma xq_mb_positive : 0<MB.
Proof.
  destruct (xqg_mblock Geo) as [M0 [_ E]];assert (O:0<OC) by exact (xq_oc_positive s Shape).
  rewrite E in O;destruct MB;[lia|lia].
Qed.
Lemma xq_op_positive : 0<OP.
Proof. unfold OP,xq_out_plane;exact (xq_out_plane_positive s Shape). Qed.
Lemma xq_oc_pos : 0<OC.
Proof. exact (xq_oc_positive s Shape). Qed.

(** Coordinates of an output index: row [r = b*OC + oc] and position [j]. *)
Definition xq_out_row idx := idx/OP.
Definition xq_out_pos idx := idx mod OP.
Definition xq_out_channel idx := xq_out_row idx mod OC.
Definition xq_out_batch idx := xq_out_row idx/OC.
Definition xq_out_od idx := tq_pos_d q (xq_out_pos idx).
Definition xq_out_oh idx := tq_pos_h q (xq_out_pos idx).
Definition xq_out_ow idx := tq_pos_w q (xq_out_pos idx).
(** Tile and slot of an output. *)
Definition xq_out_cseg idx := (xq_out_ow idx/SW)/C.
Definition xq_out_rgroup idx := (xq_out_oh idx/SH)/TR.
Definition xq_out_tile idx :=
  (xq_out_batch idx*TPB+(((xq_out_od idx/SD)*RT+xq_out_rgroup idx)*CT+xq_out_cseg idx)*PH+
   xq_pos_phase s (xq_out_pos idx))*MB+xq_out_channel idx/MBK.
Definition xq_out_slot idx := ((xq_out_oh idx/SH) mod TR)*C+(xq_out_ow idx/SW) mod C.
Definition xq_out_m idx := xq_out_channel idx mod MBK.
Definition xq_out_block idx := xq_out_tile idx mod grid.
Definition xq_out_count idx := xq_out_tile idx/grid.

(** ** Decomposition of a tile and a slot *)
Lemma xq_tile_decompose : forall t,
  t=((xq_tile_batch s g t*TPB+((xq_tile_plane s g t*RT+xq_tile_rgroup s g t)*CT+
      xq_tile_cseg s g t)*PH+xq_tile_phase s g t)*MB+xq_tile_mblock s g t) /\
  xq_tile_mblock s g t<MB /\ xq_tile_cseg s g t<CT /\ xq_tile_rgroup s g t<RT /\ xq_tile_phase s g t<PH.
Proof.
  intros t;pose proof xq_tpb_positive as Tp;pose proof xq_mb_positive as Mp;pose proof xq_ct_positive as Ct;
    pose proof xq_rt_positive as Rt;pose proof xq_ph_positive as Pp.
  unfold xq_tile_batch,xq_tile_plane,xq_tile_rgroup,xq_tile_cseg,xq_tile_mblock,xq_tile_phase,xq_tile_spatial,
    xq_tile_within,xq_tile_rest;fold MB TPB PH CT RT.
  set (u0:=t/MB);set (pt:=u0 mod TPB);set (sp:=pt/PH);set (u:=sp/CT).
  pose proof (Nat.div_mod t MB ltac:(lia)) as E1;fold u0 in E1.
  pose proof (Nat.div_mod u0 TPB ltac:(lia)) as E2;fold pt in E2.
  pose proof (Nat.div_mod pt PH ltac:(lia)) as E3;fold sp in E3.
  pose proof (Nat.div_mod sp CT ltac:(lia)) as E4;fold u in E4.
  pose proof (Nat.div_mod u RT ltac:(lia)) as E5.
  split;[|split;[apply Nat.mod_upper_bound;lia|split;[apply Nat.mod_upper_bound;lia|split;apply Nat.mod_upper_bound;lia]]].
  replace (u/RT*RT+u mod RT) with u by lia.
  replace (u*CT+sp mod CT) with sp by lia.
  replace (sp*PH+pt mod PH) with pt by lia.
  replace (u0/TPB*TPB+pt) with u0 by lia.
  lia.
Qed.

(** The coordinates of an active slot. *)
Lemma xq_active_slot_coordinates : forall t n,xq_slot_activeb s g t n=true ->
  let p:=xq_slot_position s g t n in
  tq_pos_d q p=xq_slot_od s g t /\ tq_pos_h q p=xq_slot_oh s g t n /\ tq_pos_w q p=xq_slot_ow s g t n /\
  xq_slot_od s g t<tq_out_d q /\ xq_slot_oh s g t n<tq_out_h q /\ xq_slot_ow s g t n<tq_out_w q.
Proof.
  intros t n Active p;unfold xq_slot_activeb in Active;repeat rewrite Bool.andb_true_iff in Active.
  destruct Active as [[D H] Wd];apply Nat.ltb_lt in D,H,Wd;fold q in D,H,Wd.
  unfold p,xq_slot_position,tq_pos_d,tq_pos_h,tq_pos_w;fold q.
  set (pd:=xq_slot_od s g t) in *;set (ph:=xq_slot_oh s g t n) in *;set (pw:=xq_slot_ow s g t n) in *.
  rewrite (tc_div_eq ((pd*tq_out_h q+ph)*tq_out_w q+pw) (tq_out_w q) (pd*tq_out_h q+ph) pw) by lia.
  rewrite (tc_mod_eq ((pd*tq_out_h q+ph)*tq_out_w q+pw) (tq_out_w q) (pd*tq_out_h q+ph) pw) by lia.
  rewrite (tc_div_eq (pd*tq_out_h q+ph) (tq_out_h q) pd ph) by lia.
  rewrite (tc_mod_eq (pd*tq_out_h q+ph) (tq_out_h q) pd ph) by lia.
  repeat split;lia.
Qed.

(** The output coordinates of an active slot recover its tile and slot. *)
Lemma xq_slot_recovery : forall t n,n<xq_slots g -> xq_slot_activeb s g t n=true ->
  let p:=xq_slot_position s g t n in
  p<OP /\ xq_pos_phase s p=xq_tile_phase s g t /\ tq_pos_d q p/SD=xq_tile_plane s g t /\
  (tq_pos_h q p/SH)/TR=xq_tile_rgroup s g t /\ (tq_pos_w q p/SW)/C=xq_tile_cseg s g t /\
  ((tq_pos_h q p/SH) mod TR)*C+(tq_pos_w q p/SW) mod C=n.
Proof.
  intros t n N A p.
  destruct (xq_active_slot_coordinates t n A) as [Pd [Ph [Pw [Od [Oh Ow]]]]];fold p in Pd,Ph,Pw.
  assert (PB:p<OP).
  { unfold p,xq_slot_position,OP,xq_out_plane,tq_out_plane;fold q.
    assert (xq_slot_od s g t*tq_out_h q+xq_slot_oh s g t n<tq_out_d q*tq_out_h q) by nia;nia. }
  destruct (xq_tile_decompose t) as [_ [_ [Cs [Rg Pt]]]].
  pose proof (xqg_cols Geo) as C0;pose proof (xqg_trows Geo) as R0.
  destruct (xqs_d _ Shape) as [_ _ Sd0 _ Od0];destruct (xqs_h _ Shape) as [_ _ Sh0 _ Oh0];destruct (xqs_w _ Shape) as [_ _ Sw0 _ Ow0].
  fold q SD SH SW in Sd0,Sh0,Sw0.
  unfold xq_slot_od,xq_slot_oh,xq_slot_ow in Pd,Ph,Pw;fold q SD SH SW C TR in Pd,Ph,Pw.
  set (ph:=xq_tile_phase s g t) in *;set (qd:=xq_tile_plane s g t) in *;set (rg:=xq_tile_rgroup s g t) in *;
    set (cs:=xq_tile_cseg s g t) in *.
  unfold xq_slots in N;fold C TR in N.
  assert (PHq:PH=SD*SH*SW) by reflexivity.
  set (rd:=tq_phase_rd q ph);set (rh:=tq_phase_rh q ph);set (rw:=tq_phase_rw q ph).
  assert (Rw:rw<SW) by (unfold rw,tq_phase_rw;apply Nat.mod_upper_bound;lia).
  assert (Rh:rh<SH) by (unfold rh,tq_phase_rh;apply Nat.mod_upper_bound;lia).
  assert (Rd:rd<SD) by (unfold rd,tq_phase_rd;fold SW SH;apply Nat.Div0.div_lt_upper_bound,Nat.Div0.div_lt_upper_bound;nia).
  assert (PhE:ph=(rd*SH+rh)*SW+rw).
  { unfold rd,rh,rw,tq_phase_rd,tq_phase_rh,tq_phase_rw;fold SW SH.
    pose proof (Nat.div_mod ph SW ltac:(lia));pose proof (Nat.div_mod (ph/SW) SH ltac:(lia));nia. }
  assert (Nr:n/C<TR) by (apply Nat.Div0.div_lt_upper_bound;nia).
  assert (Nm:n mod C<C) by (apply Nat.mod_upper_bound;lia).
  assert (E1:tq_pos_d q p mod SD=rd) by (rewrite Pd;apply (tc_mod_eq _ _ qd);lia).
  assert (E2:tq_pos_d q p/SD=qd) by (rewrite Pd;apply (tc_div_eq _ _ _ rd);lia).
  assert (E3:tq_pos_h q p mod SH=rh) by (rewrite Ph;apply (tc_mod_eq _ _ (rg*TR+n/C));lia).
  assert (E4:tq_pos_h q p/SH=rg*TR+n/C) by (rewrite Ph;apply (tc_div_eq _ _ _ rh);lia).
  assert (E5:tq_pos_w q p mod SW=rw) by (rewrite Pw;apply (tc_mod_eq _ _ (cs*C+n mod C));lia).
  assert (E6:tq_pos_w q p/SW=cs*C+n mod C) by (rewrite Pw;apply (tc_div_eq _ _ _ rw);lia).
  split;[exact PB|split;[|split;[exact E2|split;[|split]]]].
  - unfold xq_pos_phase;fold q SD SH SW;rewrite E1,E3,E5;symmetry;exact PhE.
  - rewrite E4;apply (tc_div_eq _ _ _ (n/C));lia.
  - rewrite E6;apply (tc_div_eq _ _ _ (n mod C));lia.
  - rewrite E4,E6.
    rewrite (tc_mod_eq (rg*TR+n/C) TR rg (n/C)) by lia.
    rewrite (tc_mod_eq (cs*C+n mod C) C cs (n mod C)) by lia.
    pose proof (Nat.div_mod n C ltac:(lia));lia.
Qed.

(** The outputs of a tile, and their coordinates. *)
Lemma xq_tile_outputs_member : forall t idx v,
  In (idx,v) (xq_tile_outputs s g rows W X t) ->
  exists m n,m<MBK /\ n<xq_slots g /\ xq_slot_activeb s g t n=true /\
  xq_tile_batch s g t*OC+xq_tile_channel s g t m<rows /\
  idx=xq_output_index s (xq_tile_batch s g t*OC+xq_tile_channel s g t m) (xq_slot_position s g t n) /\
  v=xq_phase_chain s W X (xq_tile_batch s g t*OC+xq_tile_channel s g t m) (xq_slot_position s g t n).
Proof.
  intros t idx v Member;unfold xq_tile_outputs in Member.
  apply in_flat_map in Member as [m [Mm Member]];apply in_seq in Mm.
  apply in_flat_map in Member as [n [Nn Member]];apply in_seq in Nn.
  destruct (xq_slot_activeb s g t n && Nat.ltb _ rows) eqn:Active;[|contradiction].
  apply Bool.andb_true_iff in Active as [An Ar];apply Nat.ltb_lt in Ar.
  destruct Member as [Same|[]];injection Same as <- <-.
  exists m,n;repeat split;try (unfold MBK;lia);assumption.
Qed.
Lemma xq_tile_channel_bound : forall t m,m<MBK -> xq_tile_channel s g t m<OC.
Proof.
  intros t m M;destruct (xqg_mblock Geo) as [M0 [_ E]];pose proof xq_mb_positive.
  unfold xq_tile_channel,xq_tile_mblock;pose proof (Nat.mod_upper_bound t MB ltac:(lia)) as Mb;fold MB MBK in Mb|-*.
  rewrite E;nia.
Qed.
Lemma xq_output_coordinates : forall t m n,m<MBK -> n<xq_slots g -> xq_slot_activeb s g t n=true ->
  let idx:=xq_output_index s (xq_tile_batch s g t*OC+xq_tile_channel s g t m) (xq_slot_position s g t n) in
  xq_tile_batch s g t*OC+xq_tile_channel s g t m<rows ->
  idx<rows*OP /\ xq_out_tile idx=t /\ xq_out_m idx=m /\ xq_out_slot idx=n /\
  xq_out_row idx=xq_tile_batch s g t*OC+xq_tile_channel s g t m /\ xq_out_pos idx=xq_slot_position s g t n.
Proof.
  intros t m n M N A idx Ar.
  destruct (xq_slot_recovery t n N A) as [Pp [Eph [Eqd [Erg [Ecs Eslot]]]]].
  destruct (xq_tile_decompose t) as [Dt [Tm [Tc [Tr Td]]]].
  pose proof (xq_tile_channel_bound t m M) as Ch.
  destruct (xqg_mblock Geo) as [M0 [_ E]].
  set (b:=xq_tile_batch s g t) in *;set (oc:=xq_tile_channel s g t m) in *;set (p:=xq_slot_position s g t n) in *.
  pose proof xq_op_positive as OP0;pose proof xq_oc_pos as OC0.
  unfold xq_output_index in idx;fold OP in idx.
  assert (Row:xq_out_row idx=b*OC+oc) by (unfold xq_out_row,idx;apply (tc_div_eq _ _ _ p);lia).
  assert (Pos:xq_out_pos idx=p) by (unfold xq_out_pos,idx;apply (tc_mod_eq _ _ (b*OC+oc));lia).
  assert (Cn:xq_out_channel idx=oc) by (unfold xq_out_channel;rewrite Row;apply (tc_mod_eq _ _ b);lia).
  assert (Bt:xq_out_batch idx=b) by (unfold xq_out_batch;rewrite Row;apply (tc_div_eq _ _ _ oc);lia).
  assert (OcM:oc/MBK=xq_tile_mblock s g t /\ oc mod MBK=m).
  { unfold oc,xq_tile_channel;fold MBK;split;[apply (tc_div_eq _ _ _ m)|apply (tc_mod_eq _ _ (xq_tile_mblock s g t))];lia. }
  split;[unfold idx;nia|split;[|split;[|split;[|split]]]].
  - unfold xq_out_tile,xq_out_cseg,xq_out_rgroup,xq_out_od,xq_out_oh,xq_out_ow;rewrite Bt,Cn,Pos,(proj1 OcM).
    rewrite Eph,Eqd,Erg,Ecs;symmetry;exact Dt.
  - unfold xq_out_m;rewrite Cn;exact (proj2 OcM).
  - unfold xq_out_slot,xq_out_oh,xq_out_ow;rewrite Pos;exact Eslot.
  - exact Row.
  - exact Pos.
Qed.
Lemma xq_tile_outputs_coordinates : forall t idx v,
  In (idx,v) (xq_tile_outputs s g rows W X t) ->
  idx<rows*OP /\ xq_out_tile idx=t /\ v=xq_phase_chain s W X (xq_out_row idx) (xq_out_pos idx).
Proof.
  intros t idx v Member.
  destruct (xq_tile_outputs_member t idx v Member) as [m [n [M [N [A [Ar [Idx Val]]]]]]].
  destruct (xq_output_coordinates t m n M N A Ar) as [Bound [Tile [_ [_ [Row Pos]]]]].
  rewrite <-Idx in Bound,Tile,Row,Pos.
  split;[exact Bound|split;[exact Tile|rewrite Val,Row,Pos;reflexivity]].
Qed.
Lemma xq_tile_outputs_nodup : forall t,NoDup (map fst (xq_tile_outputs s g rows W X t)).
Proof.
  intros t.
  apply NoDup_map_inv with (f:=fun idx=>(xq_out_m idx,xq_out_slot idx)).
  rewrite map_map.
  unfold xq_tile_outputs.
  set (b:=xq_tile_batch s g t).
  set (F:=fun m n=>if xq_slot_activeb s g t n && Nat.ltb (b*xq_oc s+xq_tile_channel s g t m) rows
     then [(xq_output_index s (b*xq_oc s+xq_tile_channel s g t m) (xq_slot_position s g t n),
       xq_phase_chain s W X (b*xq_oc s+xq_tile_channel s g t m) (xq_slot_position s g t n))] else []).
  change (NoDup (map (fun x0=>(xq_out_m (fst x0),xq_out_slot (fst x0))) (flat_map (fun m=>flat_map (fun n=>F m n)
    (seq 0 (xq_slots g))) (seq 0 (xg_mblock g))))).
  assert (Key:forall m n,m<MBK -> n<xq_slots g ->
    F m n=[] \/ map (fun x0=>(xq_out_m (fst x0),xq_out_slot (fst x0))) (F m n)=[(m,n)]).
  { intros m n M N;unfold F;destruct (xq_slot_activeb s g t n && _) eqn:A;[right|left;reflexivity].
    apply Bool.andb_true_iff in A as [A Ar];apply Nat.ltb_lt in Ar.
    destruct (xq_output_coordinates t m n M N A Ar) as [_ [_ [Em [En _]]]].
    cbn [map fst];f_equal;f_equal;[exact Em|exact En]. }
  assert (Gen:forall ms,NoDup ms -> (forall m,In m ms -> m<MBK) ->
    NoDup (map (fun x0=>(xq_out_m (fst x0),xq_out_slot (fst x0))) (flat_map (fun m=>flat_map (fun n=>F m n)
      (seq 0 (xq_slots g))) ms)) /\
    (forall mn,In mn (map (fun x0=>(xq_out_m (fst x0),xq_out_slot (fst x0))) (flat_map (fun m=>flat_map (fun n=>F m n)
      (seq 0 (xq_slots g))) ms)) -> In (fst mn) ms)).
  { intros ms;induction ms as [|m ms IH];intros Nd Bnd;[split;[constructor|intros ? []]|].
    inversion Nd as [|? ? NotIn Nd'];subst.
    destruct (IH Nd' ltac:(intros;apply Bnd;right;assumption)) as [IHn IHm].
    assert (Inner:forall ns,NoDup ns -> (forall n,In n ns -> n<xq_slots g) ->
      NoDup (map (fun x0=>(xq_out_m (fst x0),xq_out_slot (fst x0))) (flat_map (fun n=>F m n) ns)) /\
      (forall mn,In mn (map (fun x0=>(xq_out_m (fst x0),xq_out_slot (fst x0))) (flat_map (fun n=>F m n) ns)) ->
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
    destruct (Inner (seq 0 (xq_slots g)) (seq_NoDup _ _) ltac:(intros n Nn;apply in_seq in Nn;lia)) as [In1 In2].
    cbn [flat_map];rewrite map_app.
    split.
    - apply NoDup_app;[exact In1|exact IHn|].
      intros mn Here There;destruct (In2 mn Here) as [E _];pose proof (IHm mn There) as Mem;rewrite E in Mem;contradiction.
    - intros mn Mem;apply in_app_or in Mem as [Here|There];[left;symmetry;apply (In2 mn Here)|right;apply IHm,There]. }
  apply (proj1 (Gen (seq 0 (xg_mblock g)) (seq_NoDup _ _) ltac:(intros m Mm;apply in_seq in Mm;unfold MBK;lia))).
Qed.

(** Every active output belongs to a tile and is published by it. *)
Lemma xq_tile_outputs_complete : forall idx,idx<rows*OP ->
  xq_out_tile idx<xq_tiles s g rows /\
  In (idx,xq_phase_chain s W X (xq_out_row idx) (xq_out_pos idx)) (xq_tile_outputs s g rows W X (xq_out_tile idx)).
Proof.
  intros idx Bound.
  pose proof xq_tpb_positive as Tp;pose proof xq_mb_positive as Mp;pose proof xq_ct_positive as Ctp;
    pose proof xq_rt_positive as Rtp;pose proof xq_ph_positive as Php.
  destruct (xqg_mblock Geo) as [M0 [_ E]];pose proof (xqg_cols Geo) as C0;pose proof (xqg_trows Geo) as R0.
  destruct (xqs_d _ Shape) as [_ _ Sd0 _ Od0];destruct (xqs_h _ Shape) as [_ _ Sh0 _ Oh0];destruct (xqs_w _ Shape) as [_ _ Sw0 _ Ow0].
  fold q SD SH SW in Sd0,Sh0,Sw0;fold q in Od0,Oh0,Ow0.
  pose proof xq_op_positive as OP0;pose proof xq_oc_pos as OC0.
  set (r:=xq_out_row idx);set (j:=xq_out_pos idx).
  assert (Idx:idx=r*OP+j) by (unfold r,j,xq_out_row,xq_out_pos;pose proof (Nat.div_mod idx OP ltac:(lia));lia).
  assert (Jl:j<OP) by (unfold j,xq_out_pos;apply Nat.mod_upper_bound;lia).
  assert (Rl:r<rows) by (unfold r,xq_out_row;apply Nat.Div0.div_lt_upper_bound;lia).
  set (b:=xq_out_batch idx);set (oc:=xq_out_channel idx).
  assert (Rd:r=b*OC+oc) by (unfold b,oc,xq_out_batch,xq_out_channel;fold r;pose proof (Nat.div_mod r OC ltac:(lia));lia).
  assert (Ocl:oc<OC) by (unfold oc,xq_out_channel;apply Nat.mod_upper_bound;lia).
  set (mb:=oc/MBK);set (m:=xq_out_m idx).
  assert (Od:oc=mb*MBK+m) by (unfold mb,m,xq_out_m;fold oc;pose proof (Nat.div_mod oc MBK ltac:(lia));lia).
  assert (Ml:m<MBK) by (unfold m,xq_out_m;apply Nat.mod_upper_bound;lia).
  assert (Mbl:mb<MB) by (unfold mb;apply Nat.Div0.div_lt_upper_bound;nia).
  destruct (xq_pos_ranges s Shape j Jl) as [Pd [Ph Pw]];fold q in Pd,Ph,Pw.
  set (od:=tq_pos_d q j) in *;set (oh:=tq_pos_h q j) in *;set (ow:=tq_pos_w q j) in *.
  assert (Jd:j=(od*tq_out_h q+oh)*tq_out_w q+ow).
  { unfold od,oh,ow,tq_pos_d,tq_pos_h,tq_pos_w.
    pose proof (Nat.div_mod j (tq_out_w q) ltac:(lia));pose proof (Nat.div_mod (j/tq_out_w q) (tq_out_h q) ltac:(lia));nia. }
  set (qd:=od/SD);set (qh:=oh/SH);set (qw:=ow/SW).
  set (rd:=od mod SD);set (rh:=oh mod SH);set (rw:=ow mod SW).
  assert (Rdl:rd<SD) by (apply Nat.mod_upper_bound;lia);assert (Rhl:rh<SH) by (apply Nat.mod_upper_bound;lia);
    assert (Rwl:rw<SW) by (apply Nat.mod_upper_bound;lia).
  assert (OdE:od=SD*qd+rd) by (apply Nat.div_mod;lia);assert (OhE:oh=SH*qh+rh) by (apply Nat.div_mod;lia);
    assert (OwE:ow=SW*qw+rw) by (apply Nat.div_mod;lia).
  set (ph:=xq_pos_phase s j).
  destruct (xq_pos_phase_residues s Shape j) as [Phl [PRd [PRh PRw]]];fold q ph in Phl,PRd,PRh,PRw.
  fold od oh ow SD SH SW rd rh rw in PRd,PRh,PRw.
  change (tq_phases q) with PH in Phl.
  assert (Qdl:qd<xq_qd s).
  { unfold xq_qd;fold q SD;
    apply (Nat.lt_le_trans _ ((od+SD)/SD));[rewrite (tc_div_eq (od+SD) SD (qd+1) rd) by lia;lia|apply Nat.Div0.div_le_mono;lia]. }
  assert (Qhl:qh<xq_qh s).
  { unfold xq_qh;fold q SH;apply (Nat.lt_le_trans _ ((oh+SH)/SH));[rewrite (tc_div_eq (oh+SH) SH (qh+1) rh) by lia;lia|apply Nat.Div0.div_le_mono;lia]. }
  assert (Qwl:qw<xq_qw s).
  { unfold xq_qw;fold q SW;apply (Nat.lt_le_trans _ ((ow+SW)/SW));[rewrite (tc_div_eq (ow+SW) SW (qw+1) rw) by lia;lia|apply Nat.Div0.div_le_mono;lia]. }
  set (cs:=qw/C);set (rg:=qh/TR).
  assert (Csl:cs<CT).
  { unfold cs,CT,xq_col_tiles;fold C;apply Nat.Div0.div_lt_upper_bound.
    pose proof (Nat.div_mod (xq_qw s+C-1) C ltac:(lia)).
    pose proof (Nat.mod_upper_bound (xq_qw s+C-1) C ltac:(lia));nia. }
  assert (Rgl:rg<RT).
  { unfold rg,RT,xq_row_tiles;fold TR;apply Nat.Div0.div_lt_upper_bound.
    pose proof (Nat.div_mod (xq_qh s+TR-1) TR ltac:(lia)).
    pose proof (Nat.mod_upper_bound (xq_qh s+TR-1) TR ltac:(lia));nia. }
  set (sp:=(qd*RT+rg)*CT+cs).
  assert (Spl:sp<xq_qd s*RT*CT).
  { unfold sp.
    assert (A1:qd*RT+rg<xq_qd s*RT) by (assert ((qd+1)*RT<=xq_qd s*RT) by (apply Nat.mul_le_mono_r;lia);nia).
    assert ((qd*RT+rg+1)*CT<=xq_qd s*RT*CT) by (apply Nat.mul_le_mono_r;lia).
    nia. }
  set (pt:=sp*PH+ph).
  assert (Ptl:pt<TPB).
  { assert (A:(sp+1)*PH<=xq_qd s*RT*CT*PH) by (apply Nat.mul_le_mono_r;lia).
    assert (B:pt<(sp+1)*PH) by (unfold pt;rewrite Nat.mul_add_distr_r,Nat.mul_1_l;lia).
    unfold TPB,xq_tiles_per_batch;fold RT CT PH;lia. }
  assert (Tile:xq_out_tile idx=(b*TPB+pt)*MB+mb).
  { unfold xq_out_tile,xq_out_cseg,xq_out_rgroup,xq_out_od,xq_out_oh,xq_out_ow;fold b oc j od oh ow qd qh qw ph;
      fold cs rg;unfold pt,sp,mb;lia. }
  assert (Bl:b<xq_active_batches s rows).
  { unfold xq_active_batches;fold OC;apply (Nat.lt_le_trans _ ((r+OC)/OC));
      [rewrite (tc_div_eq (r+OC) OC (b+1) oc) by lia;lia|apply Nat.Div0.div_le_mono;lia]. }
  split;[rewrite Tile;unfold xq_tiles;fold MB TPB;
    assert (B1:b*TPB+pt<xq_active_batches s rows*TPB) by (assert ((b+1)*TPB<=xq_active_batches s rows*TPB) by (apply Nat.mul_le_mono_r;lia);nia);
    assert ((b*TPB+pt+1)*MB<=xq_active_batches s rows*TPB*MB) by (apply Nat.mul_le_mono_r;lia);nia|].
  set (t:=xq_out_tile idx) in *.
  assert (TMb:xq_tile_mblock s g t=mb) by (unfold xq_tile_mblock;fold MB;rewrite Tile;apply (tc_mod_eq _ _ (b*TPB+pt));lia).
  assert (TRest:xq_tile_rest s g t=b*TPB+pt) by (unfold xq_tile_rest;fold MB;rewrite Tile;apply (tc_div_eq _ _ _ mb);lia).
  assert (TB:xq_tile_batch s g t=b) by (unfold xq_tile_batch;fold TPB;rewrite TRest;apply (tc_div_eq _ _ _ pt);lia).
  assert (TW:xq_tile_within s g t=pt) by (unfold xq_tile_within;fold TPB;rewrite TRest;apply (tc_mod_eq _ _ b);lia).
  assert (TPh:xq_tile_phase s g t=ph) by (unfold xq_tile_phase;fold PH;rewrite TW;unfold pt;apply (tc_mod_eq _ _ sp);lia).
  assert (TSp:xq_tile_spatial s g t=sp) by (unfold xq_tile_spatial;fold PH;rewrite TW;unfold pt;apply (tc_div_eq _ _ _ ph);lia).
  assert (TCs:xq_tile_cseg s g t=cs).
  { unfold xq_tile_cseg;fold CT;rewrite TSp;unfold sp;apply (tc_mod_eq _ _ (qd*RT+rg));lia. }
  assert (TU:xq_tile_spatial s g t/CT=qd*RT+rg) by (rewrite TSp;unfold sp;apply (tc_div_eq _ _ _ cs);lia).
  assert (TRg:xq_tile_rgroup s g t=rg) by (unfold xq_tile_rgroup;fold CT RT;rewrite TU;apply (tc_mod_eq _ _ qd);lia).
  assert (TPd:xq_tile_plane s g t=qd) by (unfold xq_tile_plane;fold CT RT;rewrite TU;apply (tc_div_eq _ _ _ rg);lia).
  set (n:=xq_out_slot idx).
  assert (Nd:n=(qh mod TR)*C+qw mod C) by reflexivity.
  assert (Nl:n<xq_slots g).
  { unfold xq_slots;fold C TR;rewrite Nd;pose proof (Nat.mod_upper_bound qh TR ltac:(lia));pose proof (Nat.mod_upper_bound qw C ltac:(lia)).
    assert ((qh mod TR+1)*C<=TR*C) by (apply Nat.mul_le_mono_r;lia);nia. }
  assert (Nc:n/C=qh mod TR /\ n mod C=qw mod C).
  { rewrite Nd;split;[apply (tc_div_eq _ _ _ (qw mod C))|apply (tc_mod_eq _ _ (qh mod TR))];
      try (apply Nat.mod_upper_bound;lia);lia. }
  assert (QhD:qh=rg*TR+qh mod TR) by (unfold rg;pose proof (Nat.div_mod qh TR ltac:(lia));lia).
  assert (QwD:qw=cs*C+qw mod C) by (unfold cs;pose proof (Nat.div_mod qw C ltac:(lia));lia).
  assert (SOd:xq_slot_od s g t=od) by (unfold xq_slot_od;fold q SD;rewrite TPd,TPh,PRd;lia).
  assert (SOh:xq_slot_oh s g t n=oh) by (unfold xq_slot_oh;fold q SH C TR;rewrite TRg,TPh,PRh,(proj1 Nc);lia).
  assert (SOw:xq_slot_ow s g t n=ow) by (unfold xq_slot_ow;fold q SW C;rewrite TCs,TPh,PRw,(proj2 Nc);lia).
  assert (Active:xq_slot_activeb s g t n=true).
  { unfold xq_slot_activeb;fold q;rewrite SOd,SOh,SOw.
    repeat (apply Bool.andb_true_iff;split);apply Nat.ltb_lt;lia. }
  assert (Pos:xq_slot_position s g t n=j) by (unfold xq_slot_position;fold q;rewrite SOd,SOh,SOw;lia).
  assert (Ch:xq_tile_channel s g t m=oc) by (unfold xq_tile_channel;rewrite TMb;fold MBK;lia).
  unfold xq_tile_outputs;rewrite TB.
  apply in_flat_map;exists m;split;[apply in_seq;unfold MBK in Ml;lia|].
  apply in_flat_map;exists n;split;[apply in_seq;lia|].
  rewrite Active,Ch,Pos;fold OC.
  replace (b*OC+oc) with r by lia.
  apply Nat.ltb_lt in Rl as Rl';rewrite Rl';cbn [andb].
  left;f_equal;unfold xq_output_index;fold OP;lia.
Qed.

(** ** Reachable states *)
Record xq_run_inv (state:tg_state) : Prop := {
  xqi_outside:forall bid,~bid<grid -> tg_progress state bid=0;
  xqi_bound:forall bid,bid<grid -> tg_progress state bid<=xq_block_count s g rows grid bid;
  xqi_nodup:NoDup (map fst (tg_log state));
  xqi_sound:forall idx v,In (idx,v) (tg_log state) -> idx<rows*OP /\
    xq_out_count idx<tg_progress state (xq_out_block idx) /\ v=xq_phase_chain s W X (xq_out_row idx) (xq_out_pos idx);
  xqi_complete:forall idx,idx<rows*OP -> xq_out_count idx<tg_progress state (xq_out_block idx) ->
    exists v,In (idx,v) (tg_log state)}.
Lemma xq_initial_inv : xq_run_inv tg_initial.
Proof. constructor;cbn;intros;try lia;try constructor;try contradiction. Qed.

Lemma xq_block_tile_block : forall bid c,bid<grid -> (tc_block_tile grid bid c) mod grid=bid /\ (tc_block_tile grid bid c)/grid=c.
Proof. intros bid c B;unfold tc_block_tile;split;[apply (tc_mod_eq _ _ c bid)|apply (tc_div_eq _ _ c bid)];lia. Qed.
Lemma xq_block_count_bound : forall bid c,bid<grid -> tc_block_tile grid bid c<xq_tiles s g rows -> c<xq_block_count s g rows grid bid.
Proof.
  intros bid c B T;unfold xq_block_count,tc_block_tile in *.
  destruct (Nat.ltb_spec bid (xq_tiles s g rows));[|lia].
  apply (Nat.lt_le_trans _ ((c*grid+grid)/grid));[rewrite (Nat.div_add_l c grid grid) by lia;rewrite Nat.div_same by lia;lia|].
  apply Nat.Div0.div_le_mono;lia.
Qed.
Lemma xq_out_block_bound : forall idx,xq_out_block idx<grid.
Proof. intros;apply Nat.mod_upper_bound;lia. Qed.
Lemma xq_out_tile_decomposition : forall idx,tc_block_tile grid (xq_out_block idx) (xq_out_count idx)=xq_out_tile idx.
Proof. intros;unfold tc_block_tile,xq_out_block,xq_out_count;pose proof (Nat.div_mod (xq_out_tile idx) grid ltac:(lia));lia. Qed.

Theorem xq_step_inv : forall action state next,xq_run_inv state ->
  xq_machine_step s g rows grid W X action state next -> xq_run_inv next.
Proof.
  intros action state next Inv Step;destruct Step as [bid state B t Tile].
  set (c:=tg_progress state bid) in *.
  destruct (xq_block_tile_block bid c B) as [TB TC];fold t in TB,TC.
  assert (CB:c<xq_block_count s g rows grid bid) by (apply xq_block_count_bound;assumption).
  assert (Prog:forall bid',tg_set_progress (tg_progress state) bid (S c) bid'=
    if Nat.eqb bid' bid then S c else tg_progress state bid') by reflexivity.
  constructor;cbn [tg_progress tg_log].
  - intros bid' Out;rewrite Prog;destruct (Nat.eqb_spec bid' bid) as [E|N];[rewrite E in Out;contradiction|apply (xqi_outside _ Inv);assumption].
  - intros bid' B';rewrite Prog;destruct (Nat.eqb_spec bid' bid) as [E|N];[rewrite E;lia|apply (xqi_bound _ Inv);assumption].
  - rewrite map_app,map_rev;apply NoDup_app.
    + apply NoDup_rev,xq_tile_outputs_nodup.
    + apply (xqi_nodup _ Inv).
    + intros idx Fresh Old.
      apply in_rev in Fresh;apply in_map_iff in Fresh as [[i v] [E Fresh]];cbn in E;subst i.
      apply in_map_iff in Old as [[i v'] [E Old]];cbn in E;subst i.
      destruct (xq_tile_outputs_coordinates t idx v Fresh) as [_ [OT _]].
      destruct (xqi_sound _ Inv idx v' Old) as [_ [Count _]].
      unfold xq_out_block,xq_out_count in Count;rewrite OT,TB,TC in Count;lia.
  - intros idx v Member;apply in_app_or in Member as [Fresh|Old].
    + apply in_rev in Fresh.
      destruct (xq_tile_outputs_coordinates t idx v Fresh) as [Bound [OT Val]].
      split;[exact Bound|split;[|exact Val]].
      rewrite Prog;unfold xq_out_block,xq_out_count;rewrite OT,TB,TC,Nat.eqb_refl;lia.
    + destruct (xqi_sound _ Inv idx v Old) as [Bound [Count Rel]];split;[exact Bound|split;[|exact Rel]].
      rewrite Prog;destruct (Nat.eqb_spec (xq_out_block idx) bid) as [E|N];[|exact Count].
      rewrite E in Count;fold c in Count;lia.
  - intros idx Bound Count;rewrite Prog in Count.
    destruct (Nat.eqb_spec (xq_out_block idx) bid) as [E|N].
    + destruct (Nat.eq_dec (xq_out_count idx) c) as [Same|Other].
      * destruct (xq_tile_outputs_complete idx Bound) as [_ Member].
        assert (OT:xq_out_tile idx=t) by (rewrite <-xq_out_tile_decomposition,E,Same;reflexivity).
        rewrite OT in Member;eexists;apply in_or_app;left;apply (proj1 (in_rev _ _)),Member.
      * destruct (xqi_complete _ Inv idx Bound) as [v Old];[rewrite E;fold c;lia|].
        exists v;apply in_or_app;right;exact Old.
    + destruct (xqi_complete _ Inv idx Bound Count) as [v Old];exists v;apply in_or_app;right;exact Old.
Qed.
Theorem xq_run_inv_preserved : forall actions state final,xq_run_inv state ->
  xq_run s g rows grid W X actions state final -> xq_run_inv final.
Proof. intros actions state final Inv Run;induction Run;[exact Inv|apply IHRun;eapply xq_step_inv;eassumption]. Qed.

(** A finished state publishes every active output exactly once. *)
Theorem xq_finished_permutation : forall state,xq_run_inv state -> xq_finished s g rows grid state ->
  Permutation (map fst (tg_log state)) (seq 0 (rows*OP)).
Proof.
  intros state Inv Done;apply NoDup_Permutation;[apply (xqi_nodup _ Inv)|apply seq_NoDup|].
  intros idx;split.
  - intros Member;apply in_map_iff in Member as [[i v] [E Member]];cbn in E;subst i.
    destruct (xqi_sound _ Inv idx v Member) as [Bound _];apply in_seq;lia.
  - intros Member;apply in_seq in Member as [_ Bound];cbn in Bound.
    destruct (xq_tile_outputs_complete idx Bound) as [Tile _].
    rewrite <-xq_out_tile_decomposition in Tile.
    pose proof (xq_block_count_bound _ _ (xq_out_block_bound idx) Tile) as CB.
    rewrite <-(Done (xq_out_block idx) (xq_out_block_bound idx)) in CB.
    destruct (xqi_complete _ Inv idx Bound CB) as [v Member];apply in_map_iff;exists (idx,v);split;[reflexivity|exact Member].
Qed.

(** ** Progress *)
Lemma xq_count_tile : forall bid c,bid<grid -> c<xq_block_count s g rows grid bid -> tc_block_tile grid bid c<xq_tiles s g rows.
Proof.
  intros bid c B Cb;unfold xq_block_count,tc_block_tile in *.
  destruct (Nat.ltb_spec bid (xq_tiles s g rows)) as [T|T];[|lia].
  assert (c*grid<=xq_tiles s g rows-bid+grid-1-grid).
  { assert (c+1<=(xq_tiles s g rows-bid+grid-1)/grid) by lia.
    assert ((c+1)*grid<=(xq_tiles s g rows-bid+grid-1)/grid*grid) by (apply Nat.mul_le_mono_r;lia).
    pose proof (Nat.div_mod (xq_tiles s g rows-bid+grid-1) grid ltac:(lia)).
    pose proof (Nat.mod_upper_bound (xq_tiles s g rows-bid+grid-1) grid ltac:(lia));nia. }
  lia.
Qed.
Theorem xq_maximal_finished : forall state,xq_run_inv state ->
  (forall action next,~xq_machine_step s g rows grid W X action state next) -> xq_finished s g rows grid state.
Proof.
  intros state Inv Stuck bid B.
  destruct (Nat.eq_dec (tg_progress state bid) (xq_block_count s g rows grid bid)) as [E|N];[exact E|exfalso].
  pose proof (xqi_bound _ Inv bid B) as Bound.
  assert (Less:tg_progress state bid<xq_block_count s g rows grid bid) by lia.
  apply (Stuck bid _ (XqStep s g rows grid W X bid state B (xq_count_tile bid _ B Less))).
Qed.

Definition xq_work state := tg_nsum grid (fun bid=>xq_block_count s g rows grid bid-tg_progress state bid).
Lemma xq_step_work : forall action state next,xq_run_inv state ->
  xq_machine_step s g rows grid W X action state next -> xq_work next<xq_work state.
Proof.
  intros action state next Inv Step;destruct Step as [bid state B t Tile];unfold xq_work;cbn [tg_progress].
  pose proof (xq_block_count_bound bid _ B Tile) as CB.
  apply (tg_nsum_lt grid _ _ bid);[|exact B|].
  - intros bid' B';unfold tg_set_progress;destruct (Nat.eqb_spec bid' bid) as [->|N1];lia.
  - unfold tg_set_progress;rewrite Nat.eqb_refl;lia.
Qed.
Theorem xq_finished_run_exists : forall state,xq_run_inv state ->
  exists actions final,xq_run s g rows grid W X actions state final /\ xq_finished s g rows grid final.
Proof.
  intros state Inv.
  remember (xq_work state) as k eqn:Work;revert state Inv Work.
  induction k as [k IH] using (well_founded_induction lt_wf);intros state Inv Work.
  destruct (tc_all_or_open (fun bid _=>tg_progress state bid=xq_block_count s g rows grid bid) grid 1
    (fun bid _=>Nat.eq_dec _ _)) as [All|[bid [z [B [Z Open]]]]].
  - exists [],state;split;[constructor|intros bid B;exact (All bid 0 B ltac:(lia))].
  - pose proof (xqi_bound _ Inv bid B) as Bound.
    assert (Less:tg_progress state bid<xq_block_count s g rows grid bid) by lia.
    pose proof (XqStep s g rows grid W X bid state B (xq_count_tile bid _ B Less)) as Step.
    set (next:={|tg_progress:=tg_set_progress (tg_progress state) bid (S (tg_progress state bid));
      tg_log:=rev (xq_tile_outputs s g rows W X (tc_block_tile grid bid (tg_progress state bid)))++tg_log state|}) in Step.
    destruct (IH (xq_work next) ltac:(rewrite Work;exact (xq_step_work _ _ _ Inv Step)) next
      (xq_step_inv _ _ _ Inv Step) eq_refl) as [actions [final [Run Finished]]].
    exists (bid::actions),final;split;[econstructor;[exact Step|exact Run]|exact Finished].
Qed.

(** A finished reachable state publishes every active output once with the declared source chain. *)
Theorem xq_finished_outputs_source : forall state,xq_run_inv state -> xq_finished s g rows grid state ->
  xq_outputs_source s rows (fun idx=>xq_chain s W X (idx/OP) (idx mod OP)) state.
Proof.
  intros state Inv Done;split;[exact (xqi_nodup _ Inv)|split;[exact (xq_finished_permutation state Inv Done)|]].
  intros idx v Member;destruct (xqi_sound _ Inv idx v Member) as [_ [_ Value]].
  rewrite Value;unfold xq_out_row,xq_out_pos;apply xq_phase_chain_source,Shape.
Qed.
End Runs.

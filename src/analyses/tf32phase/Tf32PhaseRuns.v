(** Runs of the TF32 phase machine (#442). Every reachable state publishes each output at most once,
    with a value its block may publish; a finished state publishes every active output; under the
    device premise and the progress premise every maximal run is finished and a finished run
    exists. The tiles partition the outputs: an output's tile is its depth/height phase class,
    phase-domain plane, row group and column segment, and its slot is its width phase's sub-block
    position. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaChain Tf32MmaOutput Tf32MmaRuns.
From Kcert.Analyses.tf32conv Require Import Tf32ConvRuns.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseShape Tf32PhaseOutput.
Import ListNotations.
Open Scope nat_scope.

Section Runs.
Variable native:mma_tf32_dot->Z->Prop.
Variable s:tq_shape.
Variable g:tg_geometry.
Variables rows grid:nat.
Variables w x:nat->Z.
Hypothesis ShapeValid:tq_shape_validb s=true.
Hypothesis GeometryValid:tq_geometry_validb s g=true.
Hypothesis GridPositive:0<grid.
Let Shape:=tq_shape_validb_facts s ShapeValid.
Let OC:=tq_out_channels s.
Let OP:=tq_out_plane s.
Let MB:=tq_mblocks s g.
Let TPB:=tq_tiles_per_batch s g.
Let DH:=tq_dh_phases s.
Let SUB:=tq_sub s g.
Let SD:=tq_step_d s.
Let SH:=tq_step_h s.
Let SW:=tq_step_w s.

Record tq_geometry_facts : Prop := {
  tqg_mblock:0<tg_mblock g /\ tg_mblock g mod 16=0 /\ OC=MB*tg_mblock g;
  tqg_cols:0<tg_cols g;
  tqg_trows:0<tg_trows g;
  tqg_sub:tg_cols g*tg_trows g<=SUB;
  tqg_slots:tg_slots g=SW*SUB}.
Lemma tq_geometry_facts_hold : tq_geometry_facts.
Proof.
  unfold tq_geometry_validb in GeometryValid;repeat rewrite Bool.andb_true_iff in GeometryValid.
  destruct GeometryValid as [[[[[[M0 M16] Mdiv] C0] T0] Sl] Sb].
  apply Nat.ltb_lt in M0,C0,T0;apply Nat.eqb_eq in M16,Mdiv,Sl;apply Nat.leb_le in Sb.
  destruct (tqs_w _ Shape) as [_ _ Sw0 _ _].
  constructor;try lia.
  - split;[lia|split;[lia|]].
    unfold OC,MB,tq_mblocks;pose proof (Nat.div_mod (tq_out_channels s) (tg_mblock g) ltac:(lia));lia.
  - unfold SW,SUB,tq_sub;apply Nat.Div0.mod_divides in Sl as [c Sl].
    rewrite Sl;replace (8*tq_step_w s*c) with ((8*c)*tq_step_w s) by nia;rewrite Nat.div_mul by lia;nia.
Qed.
Let Geo:=tq_geometry_facts_hold.

Lemma tq_axis_q_positive : forall out step,0<out -> 0<step -> 0<(out+step-1)/step.
Proof. intros out step O S;apply Nat.div_str_pos;lia. Qed.
Lemma tq_tpb_positive : 0<TPB.
Proof.
  unfold TPB,tq_tiles_per_batch,tq_row_tiles,tq_col_tiles,tq_qd,tq_qh,tq_qw,tq_dh_phases.
  destruct (tqs_d _ Shape) as [_ _ Sd0 _ Od0];destruct (tqs_h _ Shape) as [_ _ Sh0 _ Oh0];destruct (tqs_w _ Shape) as [_ _ Sw0 _ Ow0].
  pose proof (tqg_cols Geo);pose proof (tqg_trows Geo).
  pose proof (tq_axis_q_positive _ _ Od0 Sd0);pose proof (tq_axis_q_positive _ _ Oh0 Sh0);pose proof (tq_axis_q_positive _ _ Ow0 Sw0).
  assert (0<((tq_out_h s+tq_step_h s-1)/tq_step_h s+tg_trows g-1)/tg_trows g) by (apply Nat.div_str_pos;lia).
  assert (0<((tq_out_w s+tq_step_w s-1)/tq_step_w s+tg_cols g-1)/tg_cols g) by (apply Nat.div_str_pos;lia).
  repeat apply Nat.mul_pos_pos;lia.
Qed.
Lemma tq_mb_positive : 0<MB.
Proof. destruct (tqg_mblock Geo) as [M0 [_ E]];pose proof (tqs_oc _ Shape);unfold OC in E;nia. Qed.
Lemma tq_ct_positive : 0<tq_col_tiles s g.
Proof. pose proof tq_tpb_positive as T;unfold TPB,tq_tiles_per_batch in T;nia. Qed.
Lemma tq_rt_positive : 0<tq_row_tiles s g.
Proof. pose proof tq_tpb_positive as T;unfold TPB,tq_tiles_per_batch in T;nia. Qed.
Lemma tq_dh_positive : 0<DH.
Proof. pose proof tq_tpb_positive as T;unfold TPB,tq_tiles_per_batch in T;unfold DH;nia. Qed.

(** Coordinates of an output index: row [r = b*OC + oc] and position [j]. *)
Definition tq_out_row idx := idx/OP.
Definition tq_out_pos idx := idx mod OP.
Definition tq_out_channel idx := tq_out_row idx mod OC.
Definition tq_out_batch idx := tq_out_row idx/OC.
Definition tq_out_od idx := tq_pos_d s (tq_out_pos idx).
Definition tq_out_oh idx := tq_pos_h s (tq_out_pos idx).
Definition tq_out_ow idx := tq_pos_w s (tq_out_pos idx).
(** Tile and slot of an output. *)
Definition tq_out_dh idx := (tq_out_od idx mod SD)*SH+tq_out_oh idx mod SH.
Definition tq_out_cseg idx := (tq_out_ow idx/SW)/tg_cols g.
Definition tq_out_rgroup idx := (tq_out_oh idx/SH)/tg_trows g.
Definition tq_out_tile idx :=
  (tq_out_batch idx*TPB+(((tq_out_od idx/SD)*tq_row_tiles s g+tq_out_rgroup idx)*tq_col_tiles s g+tq_out_cseg idx)*DH+
   tq_out_dh idx)*MB+tq_out_channel idx/tg_mblock g.
Definition tq_out_slot idx :=
  (tq_out_ow idx mod SW)*SUB+((tq_out_oh idx/SH) mod tg_trows g)*tg_cols g+(tq_out_ow idx/SW) mod tg_cols g.
Definition tq_out_m idx := tq_out_channel idx mod tg_mblock g.
Definition tq_out_block idx := tq_out_tile idx mod grid.
Definition tq_out_count idx := tq_out_tile idx/grid.

(** ** Decomposition of a tile and a slot *)
Lemma tq_tile_decompose : forall t,
  t=((tq_tile_batch s g t*TPB+((tq_tile_plane s g t*tq_row_tiles s g+tq_tile_rgroup s g t)*tq_col_tiles s g+
      tq_tile_cseg s g t)*DH+tq_tile_dh s g t)*MB+tq_tile_mblock s g t) /\
  tq_tile_mblock s g t<MB /\ tq_tile_cseg s g t<tq_col_tiles s g /\ tq_tile_rgroup s g t<tq_row_tiles s g /\
  tq_tile_dh s g t<DH.
Proof.
  intros t;pose proof tq_tpb_positive as Tp;pose proof tq_mb_positive as Mp;pose proof tq_ct_positive as Ct;
    pose proof tq_rt_positive as Rt;pose proof tq_dh_positive as Dp.
  unfold tq_tile_batch,tq_tile_plane,tq_tile_rgroup,tq_tile_cseg,tq_tile_mblock,tq_tile_dh,tq_tile_spatial,
    tq_tile_within,tq_tile_rest;fold MB TPB DH.
  set (q:=t/MB);set (pt:=q mod TPB);set (sp:=pt/DH);set (u:=sp/tq_col_tiles s g).
  pose proof (Nat.div_mod t MB ltac:(lia)) as E1;fold q in E1.
  pose proof (Nat.div_mod q TPB ltac:(lia)) as E2;fold pt in E2.
  pose proof (Nat.div_mod pt DH ltac:(lia)) as E3;fold sp in E3.
  pose proof (Nat.div_mod sp (tq_col_tiles s g) ltac:(lia)) as E4;fold u in E4.
  pose proof (Nat.div_mod u (tq_row_tiles s g) ltac:(lia)) as E5.
  split;[|split;[apply Nat.mod_upper_bound;lia|split;[apply Nat.mod_upper_bound;lia|split;apply Nat.mod_upper_bound;lia]]].
  replace (u/tq_row_tiles s g*tq_row_tiles s g+u mod tq_row_tiles s g) with u by lia.
  replace (u*tq_col_tiles s g+sp mod tq_col_tiles s g) with sp by lia.
  replace (sp*DH+pt mod DH) with pt by lia.
  replace (q/TPB*TPB+pt) with q by lia.
  lia.
Qed.
Lemma tq_slot_decompose : forall n,n<tg_slots g ->
  n=tq_slot_rw s g n*SUB+(tq_slot_local s g n/tg_cols g)*tg_cols g+tq_slot_local s g n mod tg_cols g /\
  tq_slot_local s g n<SUB.
Proof.
  intros n N;pose proof (tqg_cols Geo) as C0;pose proof (tqg_slots Geo) as Sl.
  assert (S0:0<SUB) by (destruct (Nat.eq_dec SUB 0) as [Z|];[rewrite Sl,Z in N;lia|lia]).
  unfold tq_slot_rw,tq_slot_local;fold SUB.
  pose proof (Nat.div_mod n SUB ltac:(lia));pose proof (Nat.div_mod (n mod SUB) (tg_cols g) ltac:(lia)).
  split;[lia|apply Nat.mod_upper_bound;lia].
Qed.

(** The output coordinates of an active slot recover its tile and slot. *)
Lemma tq_slot_recovery : forall t n,t<tq_tiles s g rows -> n<tg_slots g -> tq_slot_activeb s g t n=true ->
  let p:=tq_slot_position s g t n in
  p<OP /\
  (tq_pos_d s p mod SD)*SH+tq_pos_h s p mod SH=tq_tile_dh s g t /\ tq_pos_d s p/SD=tq_tile_plane s g t /\
  (tq_pos_h s p/SH)/tg_trows g=tq_tile_rgroup s g t /\ (tq_pos_w s p/SW)/tg_cols g=tq_tile_cseg s g t /\
  (tq_pos_w s p mod SW)*SUB+((tq_pos_h s p/SH) mod tg_trows g)*tg_cols g+(tq_pos_w s p/SW) mod tg_cols g=n.
Proof.
  intros t n T N A p.
  destruct (tq_active_slot_coordinates s g t n Shape A) as [Pd [Ph [Pw [Rw [Lr [Od [Oh Ow]]]]]]];fold p in Pd,Ph,Pw.
  assert (PB:p<OP).
  { unfold p,tq_slot_position,OP,tq_out_plane.
    assert (tq_slot_od s g t*tq_out_h s+tq_slot_oh s g t n<tq_out_d s*tq_out_h s) by nia;nia. }
  destruct (tq_tile_decompose t) as [_ [_ [Cs [Rg Dh]]]].
  destruct (tq_slot_decompose n N) as [Nd Ln].
  pose proof (tqg_cols Geo) as C0;pose proof (tqg_trows Geo) as R0.
  destruct (tqs_d _ Shape) as [_ _ Sd0 _ Od0];destruct (tqs_h _ Shape) as [_ _ Sh0 _ Oh0];destruct (tqs_w _ Shape) as [_ _ Sw0 _ Ow0].
  fold SD SH SW in Sd0,Sh0,Sw0.
  unfold tq_slot_od,tq_slot_oh,tq_slot_ow in Pd,Ph,Pw,Od,Oh,Ow;fold SD SH SW in Pd,Ph,Pw,Od,Oh,Ow.
  set (dh:=tq_tile_dh s g t) in *;set (qd:=tq_tile_plane s g t) in *;set (rg:=tq_tile_rgroup s g t) in *;
    set (cs:=tq_tile_cseg s g t) in *;set (rw:=tq_slot_rw s g n) in *;set (l:=tq_slot_local s g n) in *.
  fold DH in Dh.
  assert (DhS:dh/SH<SD) by (apply Nat.Div0.div_lt_upper_bound;unfold DH,tq_dh_phases in Dh;fold SD SH in Dh;lia).
  assert (DhM:dh mod SH<SH) by (apply Nat.mod_upper_bound;lia).
  assert (LcM:l mod tg_cols g<tg_cols g) by (apply Nat.mod_upper_bound;lia).
  assert (E1:tq_pos_d s p mod SD=dh/SH) by (rewrite Pd;apply (tc_mod_eq _ _ qd);lia).
  assert (E2:tq_pos_d s p/SD=qd) by (rewrite Pd;apply (tc_div_eq _ _ _ (dh/SH));lia).
  assert (E3:tq_pos_h s p mod SH=dh mod SH) by (rewrite Ph;apply (tc_mod_eq _ _ (rg*tg_trows g+l/tg_cols g));lia).
  assert (E4:tq_pos_h s p/SH=rg*tg_trows g+l/tg_cols g) by (rewrite Ph;apply (tc_div_eq _ _ _ (dh mod SH));lia).
  assert (E5:tq_pos_w s p mod SW=rw) by (rewrite Pw;apply (tc_mod_eq _ _ (cs*tg_cols g+l mod tg_cols g));lia).
  assert (E6:tq_pos_w s p/SW=cs*tg_cols g+l mod tg_cols g) by (rewrite Pw;apply (tc_div_eq _ _ _ rw);lia).
  split;[|split;[|split;[|split;[|split]]]].
  - exact PB.
  - rewrite E1,E3;pose proof (Nat.div_mod dh SH ltac:(lia));lia.
  - exact E2.
  - rewrite E4;apply (tc_div_eq _ _ _ (l/tg_cols g));lia.
  - rewrite E6;apply (tc_div_eq _ _ _ (l mod tg_cols g));lia.
  - rewrite E5,E4,E6.
    rewrite (tc_mod_eq (rg*tg_trows g+l/tg_cols g) (tg_trows g) rg (l/tg_cols g)) by lia.
    rewrite (tc_mod_eq (cs*tg_cols g+l mod tg_cols g) (tg_cols g) cs (l mod tg_cols g)) by lia.
    lia.
Qed.

(** The outputs of a tile, and their coordinates. *)
Lemma tq_tile_outputs_member : forall t V idx v,
  In (idx,v) (tq_tile_outputs s g rows t V) ->
  exists m n,m<tg_mblock g /\ n<tg_slots g /\ tq_slot_activeb s g t n=true /\
  tq_tile_batch s g t*OC+tq_tile_channel s g t m<rows /\
  idx=tq_output_index s (tq_tile_batch s g t*OC+tq_tile_channel s g t m) (tq_slot_position s g t n) /\ v=V m n.
Proof.
  intros t V idx v Member;unfold tq_tile_outputs in Member.
  apply in_flat_map in Member as [m [Mm Member]];apply in_seq in Mm.
  apply in_flat_map in Member as [n [Nn Member]];apply in_seq in Nn.
  destruct (tq_slot_activeb s g t n && Nat.ltb _ rows) eqn:Active;[|contradiction].
  apply Bool.andb_true_iff in Active as [An Ar];apply Nat.ltb_lt in Ar.
  destruct Member as [Same|[]];injection Same as <- <-.
  exists m,n;repeat split;try lia;assumption.
Qed.
Lemma tq_tile_channel_bound : forall t m,m<tg_mblock g -> tq_tile_channel s g t m<OC.
Proof.
  intros t m M;destruct (tqg_mblock Geo) as [M0 [_ E]];pose proof tq_mb_positive.
  unfold tq_tile_channel,tq_tile_mblock;pose proof (Nat.mod_upper_bound t MB ltac:(lia)) as Mb;fold MB in Mb|-*.
  rewrite E;nia.
Qed.
Lemma tq_output_coordinates : forall t m n,t<tq_tiles s g rows -> m<tg_mblock g -> n<tg_slots g -> tq_slot_activeb s g t n=true ->
  tq_tile_batch s g t*OC+tq_tile_channel s g t m<rows ->
  let idx:=tq_output_index s (tq_tile_batch s g t*OC+tq_tile_channel s g t m) (tq_slot_position s g t n) in
  idx<rows*OP /\ tq_out_tile idx=t /\ tq_out_m idx=m /\ tq_out_slot idx=n.
Proof.
  intros t m n T M N A Ar idx.
  destruct (tq_slot_recovery t n T N A) as [Pp [Edh [Eqd [Erg [Ecs Eslot]]]]].
  destruct (tq_tile_decompose t) as [Dt [Tm [Tc [Tr Td]]]].
  pose proof (tq_tile_channel_bound t m M) as Ch.
  destruct (tqg_mblock Geo) as [M0 [_ E]].
  set (b:=tq_tile_batch s g t) in *;set (oc:=tq_tile_channel s g t m) in *;set (p:=tq_slot_position s g t n) in *.
  assert (OP0:0<OP) by (unfold OP;exact (tq_out_plane_positive s Shape)).
  unfold tq_output_index in idx;fold OP in idx.
  assert (Row:tq_out_row idx=b*OC+oc) by (unfold tq_out_row,idx;apply (tc_div_eq _ _ _ p);lia).
  assert (Pos:tq_out_pos idx=p) by (unfold tq_out_pos,idx;apply (tc_mod_eq _ _ (b*OC+oc));lia).
  assert (Cn:tq_out_channel idx=oc) by (unfold tq_out_channel;rewrite Row;apply (tc_mod_eq _ _ b);lia).
  assert (Bt:tq_out_batch idx=b) by (unfold tq_out_batch;rewrite Row;apply (tc_div_eq _ _ _ oc);lia).
  assert (OcM:oc/tg_mblock g=tq_tile_mblock s g t /\ oc mod tg_mblock g=m).
  { unfold oc,tq_tile_channel;split;[apply (tc_div_eq _ _ _ m)|apply (tc_mod_eq _ _ (tq_tile_mblock s g t))];lia. }
  split;[unfold idx;nia|split;[|split]].
  - unfold tq_out_tile,tq_out_dh,tq_out_cseg,tq_out_rgroup,tq_out_od,tq_out_oh,tq_out_ow;rewrite Bt,Cn,Pos,(proj1 OcM).
    rewrite Edh,Eqd,Erg,Ecs;symmetry;exact Dt.
  - unfold tq_out_m;rewrite Cn;exact (proj2 OcM).
  - unfold tq_out_slot,tq_out_oh,tq_out_ow;rewrite Pos;exact Eslot.
Qed.
Lemma tq_tile_outputs_coordinates : forall t V idx v,
  t<tq_tiles s g rows -> In (idx,v) (tq_tile_outputs s g rows t V) ->
  idx<rows*OP /\ tq_out_tile idx=t /\ v=V (tq_out_m idx) (tq_out_slot idx).
Proof.
  intros t V idx v T Member.
  destruct (tq_tile_outputs_member t V idx v Member) as [m [n [M [N [A [Ar [Idx Val]]]]]]].
  destruct (tq_output_coordinates t m n T M N A Ar) as [Bound [Tile [Em En]]].
  rewrite <-Idx in Bound,Tile,Em,En.
  split;[exact Bound|split;[exact Tile|rewrite Val,Em,En;reflexivity]].
Qed.
Lemma tq_tile_outputs_nodup : forall t V,t<tq_tiles s g rows -> NoDup (map fst (tq_tile_outputs s g rows t V)).
Proof.
  intros t V T.
  apply NoDup_map_inv with (f:=fun idx=>(tq_out_m idx,tq_out_slot idx)).
  rewrite map_map.
  unfold tq_tile_outputs.
  set (b:=tq_tile_batch s g t).
  assert (Key:forall m n,m<tg_mblock g -> n<tg_slots g ->
    (if tq_slot_activeb s g t n && Nat.ltb (b*tq_out_channels s+tq_tile_channel s g t m) rows
     then [(tq_output_index s (b*tq_out_channels s+tq_tile_channel s g t m) (tq_slot_position s g t n),V m n)] else [])=[] \/
    map (fun x0=>(tq_out_m (fst x0),tq_out_slot (fst x0)))
      (if tq_slot_activeb s g t n && Nat.ltb (b*tq_out_channels s+tq_tile_channel s g t m) rows
       then [(tq_output_index s (b*tq_out_channels s+tq_tile_channel s g t m) (tq_slot_position s g t n),V m n)] else [])=[(m,n)]).
  { intros m n M N;destruct (tq_slot_activeb s g t n && _) eqn:A;[right|left;reflexivity].
    apply Bool.andb_true_iff in A as [A Ar];apply Nat.ltb_lt in Ar.
    destruct (tq_output_coordinates t m n T M N A Ar) as [_ [_ [Em En]]].
    cbn [map fst];f_equal;f_equal;[exact Em|exact En]. }
  assert (Gen:forall ms,NoDup ms -> (forall m,In m ms -> m<tg_mblock g) ->
    NoDup (map (fun x0=>(tq_out_m (fst x0),tq_out_slot (fst x0))) (flat_map (fun m=>flat_map (fun n=>
      if tq_slot_activeb s g t n && Nat.ltb (b*tq_out_channels s+tq_tile_channel s g t m) rows
      then [(tq_output_index s (b*tq_out_channels s+tq_tile_channel s g t m) (tq_slot_position s g t n),V m n)] else [])
      (seq 0 (tg_slots g))) ms)) /\
    (forall mn,In mn (map (fun x0=>(tq_out_m (fst x0),tq_out_slot (fst x0))) (flat_map (fun m=>flat_map (fun n=>
      if tq_slot_activeb s g t n && Nat.ltb (b*tq_out_channels s+tq_tile_channel s g t m) rows
      then [(tq_output_index s (b*tq_out_channels s+tq_tile_channel s g t m) (tq_slot_position s g t n),V m n)] else [])
      (seq 0 (tg_slots g))) ms)) -> In (fst mn) ms)).
  { intros ms;induction ms as [|m ms IH];intros Nd Bnd;[split;[constructor|intros ? []]|].
    inversion Nd as [|? ? NotIn Nd'];subst.
    destruct (IH Nd' ltac:(intros;apply Bnd;right;assumption)) as [IHn IHm].
    assert (Inner:forall ns,NoDup ns -> (forall n,In n ns -> n<tg_slots g) ->
      NoDup (map (fun x0=>(tq_out_m (fst x0),tq_out_slot (fst x0))) (flat_map (fun n=>
        if tq_slot_activeb s g t n && Nat.ltb (b*tq_out_channels s+tq_tile_channel s g t m) rows
        then [(tq_output_index s (b*tq_out_channels s+tq_tile_channel s g t m) (tq_slot_position s g t n),V m n)] else []) ns)) /\
      (forall mn,In mn (map (fun x0=>(tq_out_m (fst x0),tq_out_slot (fst x0))) (flat_map (fun n=>
        if tq_slot_activeb s g t n && Nat.ltb (b*tq_out_channels s+tq_tile_channel s g t m) rows
        then [(tq_output_index s (b*tq_out_channels s+tq_tile_channel s g t m) (tq_slot_position s g t n),V m n)] else []) ns)) ->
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
    destruct (Inner (seq 0 (tg_slots g)) (seq_NoDup _ _) ltac:(intros n Nn;apply in_seq in Nn;lia)) as [In1 In2].
    cbn [flat_map];rewrite map_app.
    split.
    - apply NoDup_app;[exact In1|exact IHn|].
      intros mn Here There;destruct (In2 mn Here) as [E _];pose proof (IHm mn There) as Mem;rewrite E in Mem;contradiction.
    - intros mn Mem;apply in_app_or in Mem as [Here|There];[left;symmetry;apply (In2 mn Here)|right;apply IHm,There]. }
  apply (proj1 (Gen (seq 0 (tg_mblock g)) (seq_NoDup _ _) ltac:(intros m Mm;apply in_seq in Mm;lia))).
Qed.

(** Every active output belongs to a tile and is published by it. *)
Lemma tq_tile_outputs_complete : forall idx V,idx<rows*OP ->
  tq_out_tile idx<tq_tiles s g rows /\
  In (idx,V (tq_out_m idx) (tq_out_slot idx)) (tq_tile_outputs s g rows (tq_out_tile idx) V).
Proof.
  intros idx V Bound.
  pose proof tq_tpb_positive as Tp;pose proof tq_mb_positive as Mp;pose proof tq_ct_positive as Ctp;
    pose proof tq_rt_positive as Rtp;pose proof tq_dh_positive as Dhp.
  destruct (tqg_mblock Geo) as [M0 [_ E]];pose proof (tqg_cols Geo) as C0;pose proof (tqg_trows Geo) as R0;
    pose proof (tqg_sub Geo) as Sb;pose proof (tqg_slots Geo) as Sl.
  destruct (tqs_d _ Shape) as [_ _ Sd0 _ Od0];destruct (tqs_h _ Shape) as [_ _ Sh0 _ Oh0];destruct (tqs_w _ Shape) as [_ _ Sw0 _ Ow0].
  fold SD SH SW in Sd0,Sh0,Sw0.
  assert (OP0:0<OP) by (unfold OP;exact (tq_out_plane_positive s Shape)).
  assert (OC0:0<OC) by (unfold OC;pose proof (tqs_oc _ Shape);lia).
  set (r:=tq_out_row idx);set (j:=tq_out_pos idx).
  assert (Idx:idx=r*OP+j) by (unfold r,j,tq_out_row,tq_out_pos;pose proof (Nat.div_mod idx OP ltac:(lia));lia).
  assert (Jl:j<OP) by (unfold j,tq_out_pos;apply Nat.mod_upper_bound;lia).
  assert (Rl:r<rows) by (unfold r,tq_out_row;apply Nat.Div0.div_lt_upper_bound;lia).
  set (b:=tq_out_batch idx);set (oc:=tq_out_channel idx).
  assert (Rd:r=b*OC+oc) by (unfold b,oc,tq_out_batch,tq_out_channel;fold r;pose proof (Nat.div_mod r OC ltac:(lia));lia).
  assert (Ocl:oc<OC) by (unfold oc,tq_out_channel;apply Nat.mod_upper_bound;lia).
  set (mb:=oc/tg_mblock g);set (m:=tq_out_m idx).
  assert (Od:oc=mb*tg_mblock g+m) by (unfold mb,m,tq_out_m;fold oc;pose proof (Nat.div_mod oc (tg_mblock g) ltac:(lia));lia).
  assert (Ml:m<tg_mblock g) by (unfold m,tq_out_m;apply Nat.mod_upper_bound;lia).
  assert (Mbl:mb<MB) by (unfold mb;apply Nat.Div0.div_lt_upper_bound;nia).
  destruct (tq_pos_ranges s Shape j Jl) as [Pd [Ph Pw]].
  set (od:=tq_pos_d s j) in *;set (oh:=tq_pos_h s j) in *;set (ow:=tq_pos_w s j) in *.
  assert (Jd:j=(od*tq_out_h s+oh)*tq_out_w s+ow).
  { unfold od,oh,ow,tq_pos_d,tq_pos_h,tq_pos_w.
    pose proof (Nat.div_mod j (tq_out_w s) ltac:(lia));pose proof (Nat.div_mod (j/tq_out_w s) (tq_out_h s) ltac:(lia));nia. }
  set (qd:=od/SD);set (qh:=oh/SH);set (qw:=ow/SW).
  set (rd:=od mod SD);set (rh:=oh mod SH);set (rw:=ow mod SW).
  assert (Rdl:rd<SD) by (apply Nat.mod_upper_bound;lia);assert (Rhl:rh<SH) by (apply Nat.mod_upper_bound;lia);
    assert (Rwl:rw<SW) by (apply Nat.mod_upper_bound;lia).
  assert (OdE:od=SD*qd+rd) by (apply Nat.div_mod;lia);assert (OhE:oh=SH*qh+rh) by (apply Nat.div_mod;lia);
    assert (OwE:ow=SW*qw+rw) by (apply Nat.div_mod;lia).
  set (dh:=rd*SH+rh).
  assert (Dhl:dh<DH) by (unfold dh,DH,tq_dh_phases;fold SD SH;nia).
  assert (DhD:dh/SH=rd /\ dh mod SH=rh) by (unfold dh;split;[apply (tc_div_eq _ _ _ rh)|apply (tc_mod_eq _ _ rd)];lia).
  assert (Qdl:qd<tq_qd s).
  { unfold tq_qd;fold SD;
    apply (Nat.lt_le_trans _ ((od+SD)/SD));[rewrite (tc_div_eq (od+SD) SD (qd+1) rd) by lia;lia|apply Nat.Div0.div_le_mono;lia]. }
  assert (Qhl:qh<tq_qh s).
  { unfold tq_qh;fold SH;apply (Nat.lt_le_trans _ ((oh+SH)/SH));[rewrite (tc_div_eq (oh+SH) SH (qh+1) rh) by lia;lia|apply Nat.Div0.div_le_mono;lia]. }
  assert (Qwl:qw<tq_qw s).
  { unfold tq_qw;fold SW;apply (Nat.lt_le_trans _ ((ow+SW)/SW));[rewrite (tc_div_eq (ow+SW) SW (qw+1) rw) by lia;lia|apply Nat.Div0.div_le_mono;lia]. }
  set (cs:=qw/tg_cols g);set (rg:=qh/tg_trows g).
  assert (Csl:cs<tq_col_tiles s g).
  { unfold cs,tq_col_tiles;apply Nat.Div0.div_lt_upper_bound.
    pose proof (Nat.div_mod (tq_qw s+tg_cols g-1) (tg_cols g) ltac:(lia)).
    pose proof (Nat.mod_upper_bound (tq_qw s+tg_cols g-1) (tg_cols g) ltac:(lia));nia. }
  assert (Rgl:rg<tq_row_tiles s g).
  { unfold rg,tq_row_tiles;apply Nat.Div0.div_lt_upper_bound.
    pose proof (Nat.div_mod (tq_qh s+tg_trows g-1) (tg_trows g) ltac:(lia)).
    pose proof (Nat.mod_upper_bound (tq_qh s+tg_trows g-1) (tg_trows g) ltac:(lia));nia. }
  set (sp:=(qd*tq_row_tiles s g+rg)*tq_col_tiles s g+cs).
  assert (Spl:sp<tq_qd s*tq_row_tiles s g*tq_col_tiles s g).
  { unfold sp.
    assert (A1:qd*tq_row_tiles s g+rg<tq_qd s*tq_row_tiles s g)
      by (assert ((qd+1)*tq_row_tiles s g<=tq_qd s*tq_row_tiles s g) by (apply Nat.mul_le_mono_r;lia);nia).
    assert ((qd*tq_row_tiles s g+rg+1)*tq_col_tiles s g<=tq_qd s*tq_row_tiles s g*tq_col_tiles s g)
      by (apply Nat.mul_le_mono_r;lia).
    nia. }
  set (pt:=sp*DH+dh).
  assert (Ptl:pt<TPB).
  { unfold pt,TPB,tq_tiles_per_batch;fold DH.
    assert ((sp+1)*DH<=tq_qd s*tq_row_tiles s g*tq_col_tiles s g*DH) by (apply Nat.mul_le_mono_r;lia);nia. }
  assert (Tile:tq_out_tile idx=(b*TPB+pt)*MB+mb).
  { unfold tq_out_tile,tq_out_dh,tq_out_cseg,tq_out_rgroup,tq_out_od,tq_out_oh,tq_out_ow;fold b oc j od oh ow qd qh qw rd rh;
      fold cs rg;unfold pt,sp,dh,mb;lia. }
  assert (Bl:b<tq_active_batches s rows).
  { unfold tq_active_batches;fold OC;apply (Nat.lt_le_trans _ ((r+OC)/OC));
      [rewrite (tc_div_eq (r+OC) OC (b+1) oc) by lia;lia|apply Nat.Div0.div_le_mono;lia]. }
  split;[rewrite Tile;unfold tq_tiles;fold MB TPB;
    assert (B1:b*TPB+pt<tq_active_batches s rows*TPB) by (assert ((b+1)*TPB<=tq_active_batches s rows*TPB) by (apply Nat.mul_le_mono_r;lia);nia);
    assert ((b*TPB+pt+1)*MB<=tq_active_batches s rows*TPB*MB) by (apply Nat.mul_le_mono_r;lia);nia|].
  set (t:=tq_out_tile idx) in *.
  assert (TMb:tq_tile_mblock s g t=mb) by (unfold tq_tile_mblock;fold MB;rewrite Tile;apply (tc_mod_eq _ _ (b*TPB+pt));lia).
  assert (TRest:tq_tile_rest s g t=b*TPB+pt) by (unfold tq_tile_rest;fold MB;rewrite Tile;apply (tc_div_eq _ _ _ mb);lia).
  assert (TB:tq_tile_batch s g t=b) by (unfold tq_tile_batch;fold TPB;rewrite TRest;apply (tc_div_eq _ _ _ pt);lia).
  assert (TW:tq_tile_within s g t=pt) by (unfold tq_tile_within;fold TPB;rewrite TRest;apply (tc_mod_eq _ _ b);lia).
  assert (TDh:tq_tile_dh s g t=dh) by (unfold tq_tile_dh;fold DH;rewrite TW;unfold pt;apply (tc_mod_eq _ _ sp);lia).
  assert (TSp:tq_tile_spatial s g t=sp) by (unfold tq_tile_spatial;fold DH;rewrite TW;unfold pt;apply (tc_div_eq _ _ _ dh);lia).
  assert (TCs:tq_tile_cseg s g t=cs).
  { unfold tq_tile_cseg;rewrite TSp;unfold sp;apply (tc_mod_eq _ _ (qd*tq_row_tiles s g+rg));lia. }
  assert (TU:tq_tile_spatial s g t/tq_col_tiles s g=qd*tq_row_tiles s g+rg)
    by (rewrite TSp;unfold sp;apply (tc_div_eq _ _ _ cs);lia).
  assert (TRg:tq_tile_rgroup s g t=rg) by (unfold tq_tile_rgroup;rewrite TU;apply (tc_mod_eq _ _ qd);lia).
  assert (TPd:tq_tile_plane s g t=qd) by (unfold tq_tile_plane;rewrite TU;apply (tc_div_eq _ _ _ rg);lia).
  set (n:=tq_out_slot idx).
  set (l:=(qh mod tg_trows g)*tg_cols g+qw mod tg_cols g).
  assert (Nd:n=rw*SUB+l) by (unfold n,l,tq_out_slot,tq_out_oh,tq_out_ow;fold j oh ow qh qw rw;lia).
  assert (Ll:l<SUB).
  { unfold l;pose proof (Nat.mod_upper_bound qh (tg_trows g) ltac:(lia));pose proof (Nat.mod_upper_bound qw (tg_cols g) ltac:(lia));
    assert ((qh mod tg_trows g+1)*tg_cols g<=tg_trows g*tg_cols g) by (apply Nat.mul_le_mono_r;lia);nia. }
  assert (Nl:n<tg_slots g) by (rewrite Nd,Sl;assert ((rw+1)*SUB<=SW*SUB) by (apply Nat.mul_le_mono_r;lia);nia).
  assert (Nrw:tq_slot_rw s g n=rw /\ tq_slot_local s g n=l).
  { unfold tq_slot_rw,tq_slot_local;fold SUB;rewrite Nd;split;[apply (tc_div_eq _ _ _ l)|apply (tc_mod_eq _ _ rw)];lia. }
  assert (Lc:l/tg_cols g=qh mod tg_trows g /\ l mod tg_cols g=qw mod tg_cols g).
  { unfold l;split;[apply (tc_div_eq _ _ _ (qw mod tg_cols g))|apply (tc_mod_eq _ _ (qh mod tg_trows g))];
      try (apply Nat.mod_upper_bound;lia);lia. }
  assert (QhD:qh=rg*tg_trows g+qh mod tg_trows g) by (unfold rg;pose proof (Nat.div_mod qh (tg_trows g) ltac:(lia));lia).
  assert (QwD:qw=cs*tg_cols g+qw mod tg_cols g) by (unfold cs;pose proof (Nat.div_mod qw (tg_cols g) ltac:(lia));lia).
  assert (SOd:tq_slot_od s g t=od) by (unfold tq_slot_od;fold SD SH;rewrite TPd,TDh,(proj1 DhD);lia).
  assert (SOh:tq_slot_oh s g t n=oh)
    by (unfold tq_slot_oh;fold SH;rewrite TRg,TDh,(proj2 Nrw),(proj1 Lc),(proj2 DhD);lia).
  assert (SOw:tq_slot_ow s g t n=ow)
    by (unfold tq_slot_ow;fold SW;rewrite TCs,(proj2 Nrw),(proj2 Lc),(proj1 Nrw);lia).
  assert (Active:tq_slot_activeb s g t n=true).
  { unfold tq_slot_activeb;rewrite SOd,SOh,SOw,(proj1 Nrw),(proj2 Nrw),(proj1 Lc).
    pose proof (Nat.mod_upper_bound qh (tg_trows g) ltac:(lia)).
    repeat (apply Bool.andb_true_iff;split);apply Nat.ltb_lt;lia. }
  assert (Pos:tq_slot_position s g t n=j) by (unfold tq_slot_position;rewrite SOd,SOh,SOw;lia).
  assert (Ch:tq_tile_channel s g t m=oc) by (unfold tq_tile_channel;rewrite TMb;lia).
  unfold tq_tile_outputs;rewrite TB.
  apply in_flat_map;exists m;split;[apply in_seq;lia|].
  apply in_flat_map;exists n;split;[apply in_seq;lia|].
  rewrite Active,Ch,Pos;fold OC.
  replace (b*OC+oc) with r by lia.
  apply Nat.ltb_lt in Rl as Rl';rewrite Rl';cbn [andb].
  left;f_equal;unfold tq_output_index;fold OP;lia.
Qed.

(** ** Reachable states *)
Record tq_run_inv (state:tg_state) : Prop := {
  tqi_outside:forall bid,~bid<grid -> tg_progress state bid=0;
  tqi_bound:forall bid,bid<grid -> tg_progress state bid<=tq_block_count s g rows grid bid;
  tqi_nodup:NoDup (map fst (tg_log state));
  tqi_sound:forall idx v,In (idx,v) (tg_log state) -> idx<rows*OP /\
    tq_out_count idx<tg_progress state (tq_out_block idx) /\
    exists V,tq_tile_values native s g rows w x (tq_out_tile idx) V /\ v=V (tq_out_m idx) (tq_out_slot idx);
  tqi_complete:forall idx,idx<rows*OP -> tq_out_count idx<tg_progress state (tq_out_block idx) ->
    exists v,In (idx,v) (tg_log state)}.
Lemma tq_initial_inv : tq_run_inv tg_initial.
Proof. constructor;cbn;intros;try lia;try constructor;try contradiction. Qed.

Lemma tq_block_tile_block : forall bid c,bid<grid -> (tc_block_tile grid bid c) mod grid=bid /\ (tc_block_tile grid bid c)/grid=c.
Proof. intros bid c B;unfold tc_block_tile;split;[apply (tc_mod_eq _ _ c bid)|apply (tc_div_eq _ _ c bid)];lia. Qed.
Lemma tq_block_count_bound : forall bid c,bid<grid -> tc_block_tile grid bid c<tq_tiles s g rows -> c<tq_block_count s g rows grid bid.
Proof.
  intros bid c B T;unfold tq_block_count,tc_block_tile in *.
  destruct (Nat.ltb_spec bid (tq_tiles s g rows));[|lia].
  apply (Nat.lt_le_trans _ ((c*grid+grid)/grid));[rewrite (Nat.div_add_l c grid grid) by lia;rewrite Nat.div_same by lia;lia|].
  apply Nat.Div0.div_le_mono;lia.
Qed.
Lemma tq_out_block_bound : forall idx,tq_out_block idx<grid.
Proof. intros;apply Nat.mod_upper_bound;lia. Qed.
Lemma tq_out_tile_decomposition : forall idx,tc_block_tile grid (tq_out_block idx) (tq_out_count idx)=tq_out_tile idx.
Proof. intros;unfold tc_block_tile,tq_out_block,tq_out_count;pose proof (Nat.div_mod (tq_out_tile idx) grid ltac:(lia));lia. Qed.

Theorem tq_step_inv : forall action state next,tq_run_inv state ->
  tq_step native s g rows grid w x action state next -> tq_run_inv next.
Proof.
  intros action state next Inv Step;destruct Step as [bid state V B t Tile Values].
  set (c:=tg_progress state bid) in *.
  destruct (tq_block_tile_block bid c B) as [TB TC];fold t in TB,TC.
  assert (CB:c<tq_block_count s g rows grid bid) by (apply tq_block_count_bound;assumption).
  assert (Prog:forall bid',tg_set_progress (tg_progress state) bid (S c) bid'=
    if Nat.eqb bid' bid then S c else tg_progress state bid') by reflexivity.
  constructor;cbn [tg_progress tg_log].
  - intros bid' Out;rewrite Prog;destruct (Nat.eqb_spec bid' bid) as [E|N];[rewrite E in Out;contradiction|apply (tqi_outside _ Inv);assumption].
  - intros bid' B';rewrite Prog;destruct (Nat.eqb_spec bid' bid) as [E|N];[rewrite E;lia|apply (tqi_bound _ Inv);assumption].
  - rewrite map_app,map_rev;apply NoDup_app.
    + apply NoDup_rev,tq_tile_outputs_nodup,Tile.
    + apply (tqi_nodup _ Inv).
    + intros idx Fresh Old.
      apply in_rev in Fresh;apply in_map_iff in Fresh as [[i v] [E Fresh]];cbn in E;subst i.
      apply in_map_iff in Old as [[i v'] [E Old]];cbn in E;subst i.
      destruct (tq_tile_outputs_coordinates t V idx v Tile Fresh) as [_ [OT _]].
      destruct (tqi_sound _ Inv idx v' Old) as [_ [Count _]].
      unfold tq_out_block,tq_out_count in Count;rewrite OT,TB,TC in Count;lia.
  - intros idx v Member;apply in_app_or in Member as [Fresh|Old].
    + apply in_rev in Fresh.
      destruct (tq_tile_outputs_coordinates t V idx v Tile Fresh) as [Bound [OT Val]].
      split;[exact Bound|split].
      * rewrite Prog;unfold tq_out_block,tq_out_count;rewrite OT,TB,TC,Nat.eqb_refl;lia.
      * exists V;rewrite OT;split;[exact Values|exact Val].
    + destruct (tqi_sound _ Inv idx v Old) as [Bound [Count Rel]];split;[exact Bound|split;[|exact Rel]].
      rewrite Prog;destruct (Nat.eqb_spec (tq_out_block idx) bid) as [E|N];[|exact Count].
      rewrite E in Count;fold c in Count;lia.
  - intros idx Bound Count;rewrite Prog in Count.
    destruct (Nat.eqb_spec (tq_out_block idx) bid) as [E|N].
    + destruct (Nat.eq_dec (tq_out_count idx) c) as [Same|Other].
      * destruct (tq_tile_outputs_complete idx V Bound) as [_ Member].
        assert (OT:tq_out_tile idx=t) by (rewrite <-tq_out_tile_decomposition,E,Same;reflexivity).
        rewrite OT in Member;exists (V (tq_out_m idx) (tq_out_slot idx));apply in_or_app;left;apply (proj1 (in_rev _ _)),Member.
      * destruct (tqi_complete _ Inv idx Bound) as [v Old];[rewrite E;fold c;lia|].
        exists v;apply in_or_app;right;exact Old.
    + destruct (tqi_complete _ Inv idx Bound Count) as [v Old];exists v;apply in_or_app;right;exact Old.
Qed.
Theorem tq_run_inv_preserved : forall actions state final,tq_run_inv state ->
  tq_run native s g rows grid w x actions state final -> tq_run_inv final.
Proof. intros actions state final Inv Run;induction Run;[exact Inv|apply IHRun;eapply tq_step_inv;eassumption]. Qed.

(** A finished state publishes every active output exactly once. *)
Theorem tq_finished_permutation : forall state,tq_run_inv state -> tq_finished s g rows grid state ->
  Permutation (map fst (tg_log state)) (seq 0 (rows*OP)).
Proof.
  intros state Inv Done;apply NoDup_Permutation;[apply (tqi_nodup _ Inv)|apply seq_NoDup|].
  intros idx;split.
  - intros Member;apply in_map_iff in Member as [[i v] [E Member]];cbn in E;subst i.
    destruct (tqi_sound _ Inv idx v Member) as [Bound _];apply in_seq;lia.
  - intros Member;apply in_seq in Member as [_ Bound];cbn in Bound.
    destruct (tq_tile_outputs_complete idx (fun _ _=>0%Z) Bound) as [Tile _].
    rewrite <-tq_out_tile_decomposition in Tile.
    pose proof (tq_block_count_bound _ _ (tq_out_block_bound idx) Tile) as CB.
    rewrite <-(Done (tq_out_block idx) (tq_out_block_bound idx)) in CB.
    destruct (tqi_complete _ Inv idx Bound CB) as [v Member];apply in_map_iff;exists (idx,v);split;[reflexivity|exact Member].
Qed.

(** ** Progress under the device premises *)
(** The device premises of an admissible TF32 m16n8k8 profile (#561). *)
Variable params:mma_tf32_parameters.
Hypothesis Admissible:tc_profile_admissible params.
Hypothesis Conforming:mma_tf32_numerical_conformance params native.
Hypothesis Responds:mma_tf32_native_responds_at params native.
Hypothesis WeightsValid:tc_words_valid w.
Hypothesis InputsValid:tc_words_valid x.

Theorem tq_values_exist : forall t,exists V,tq_tile_values native s g rows w x t V.
Proof.
  intros t;unfold tq_tile_values.
  destruct (tq_guardb s g w x t) eqn:Guard.
  - destruct (tc_finite_choice (fun m n v=>tq_slot_activeb s g t n=true ->
      tq_native_chain native s g w x t (16*(tq_tile_channel s g t m/16)) (8*(n/8)) (tq_tile_channel s g t m mod 16) (n mod 8)
        (seq 0 (tq_slot_steps s g t n)) 0%Z v) (tg_mblock g) (tg_slots g)) as [V HV].
    + intros m n M N.
      destruct (tq_slot_activeb s g t n) eqn:A;[|exists 0%Z;intros Abs;discriminate].
      set (oc:=tq_tile_channel s g t m).
      pose proof (tq_tile_channel_bound t m M) as Ch;fold oc in Ch.
      assert (En:(8*(n/8)+n mod 8)%nat=n) by (pose proof (Nat.div_mod n 8 ltac:(lia));lia).
      destruct (tq_guarded_output_exists_at s g w x t (16*(oc/16)) (8*(n/8)) (oc mod 16) (n mod 8) ShapeValid GeometryValid
        WeightsValid InputsValid Guard ltac:(apply Nat.mod_upper_bound;lia) ltac:(apply Nat.mod_upper_bound;lia)
        ltac:(pose proof (Nat.div_mod oc 16 ltac:(lia));unfold OC in Ch;lia)
        ltac:(rewrite En;exact N) ltac:(rewrite En;exact A) ltac:(rewrite En;reflexivity)
        params Admissible native Conforming Responds) as [v Chain].
      rewrite En in Chain.
      exists v;intros;exact Chain.
    + exists V;intros m n M N A Ar;apply HV;assumption.
  - exists (fun m n=>tq_source_chain s w x (tq_tile_batch s g t) (tq_tile_channel s g t m) (tq_slot_position s g t n)).
    intros;reflexivity.
Qed.

Lemma tq_count_tile : forall bid c,bid<grid -> c<tq_block_count s g rows grid bid -> tc_block_tile grid bid c<tq_tiles s g rows.
Proof.
  intros bid c B C;unfold tq_block_count,tc_block_tile in *.
  destruct (Nat.ltb_spec bid (tq_tiles s g rows)) as [T|T];[|lia].
  assert (c*grid<=tq_tiles s g rows-bid+grid-1-grid).
  { assert (c+1<=(tq_tiles s g rows-bid+grid-1)/grid) by lia.
    assert ((c+1)*grid<=(tq_tiles s g rows-bid+grid-1)/grid*grid) by (apply Nat.mul_le_mono_r;lia).
    pose proof (Nat.div_mod (tq_tiles s g rows-bid+grid-1) grid ltac:(lia)).
    pose proof (Nat.mod_upper_bound (tq_tiles s g rows-bid+grid-1) grid ltac:(lia));nia. }
  lia.
Qed.
Theorem tq_maximal_finished : forall state,tq_run_inv state ->
  (forall action next,~tq_step native s g rows grid w x action state next) -> tq_finished s g rows grid state.
Proof.
  intros state Inv Stuck bid B.
  destruct (Nat.eq_dec (tg_progress state bid) (tq_block_count s g rows grid bid)) as [E|N];[exact E|exfalso].
  pose proof (tqi_bound _ Inv bid B) as Bound.
  assert (Less:tg_progress state bid<tq_block_count s g rows grid bid) by lia.
  destruct (tq_values_exist (tc_block_tile grid bid (tg_progress state bid))) as [V Values].
  apply (Stuck bid _ (TqStep native s g rows grid w x bid state V B (tq_count_tile bid _ B Less) Values)).
Qed.

Definition tq_work state := tg_nsum grid (fun bid=>tq_block_count s g rows grid bid-tg_progress state bid).
Lemma tq_step_work : forall action state next,tq_run_inv state ->
  tq_step native s g rows grid w x action state next -> tq_work next<tq_work state.
Proof.
  intros action state next Inv Step;destruct Step as [bid state V B t Tile Values];unfold tq_work;cbn [tg_progress].
  pose proof (tq_block_count_bound bid _ B Tile) as CB.
  apply (tg_nsum_lt grid _ _ bid);[|exact B|].
  - intros bid' B';unfold tg_set_progress;destruct (Nat.eqb_spec bid' bid) as [->|N1];lia.
  - unfold tg_set_progress;rewrite Nat.eqb_refl;lia.
Qed.
Theorem tq_finished_run_exists : forall state,tq_run_inv state ->
  exists actions final,tq_run native s g rows grid w x actions state final /\ tq_finished s g rows grid final.
Proof.
  intros state Inv.
  remember (tq_work state) as k eqn:Work;revert state Inv Work.
  induction k as [k IH] using (well_founded_induction lt_wf);intros state Inv Work.
  destruct (tc_all_or_open (fun bid _=>tg_progress state bid=tq_block_count s g rows grid bid) grid 1
    (fun bid _=>Nat.eq_dec _ _)) as [All|[bid [z [B [Z Open]]]]].
  - exists [],state;split;[constructor|intros bid B;exact (All bid 0 B ltac:(lia))].
  - pose proof (tqi_bound _ Inv bid B) as Bound.
    assert (Less:tg_progress state bid<tq_block_count s g rows grid bid) by lia.
    destruct (tq_values_exist (tc_block_tile grid bid (tg_progress state bid))) as [V Values].
    pose proof (TqStep native s g rows grid w x bid state V B (tq_count_tile bid _ B Less) Values) as Step.
    set (next:={|tg_progress:=tg_set_progress (tg_progress state) bid (S (tg_progress state bid));
      tg_log:=rev (tq_tile_outputs s g rows (tc_block_tile grid bid (tg_progress state bid)) V)++tg_log state|}) in Step.
    destruct (IH (tq_work next) ltac:(rewrite Work;exact (tq_step_work _ _ _ Inv Step)) next
      (tq_step_inv _ _ _ Inv Step) eq_refl) as [actions [final [Run Finished]]].
    exists (bid::actions),final;split;[econstructor;[exact Step|exact Run]|exact Finished].
Qed.
End Runs.

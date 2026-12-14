(** * Runs of the packed-slot TF32 convolution machine (#534).
    [spec/machine/Tf32ConvPacked.v] tiles the (batch, position) pairs of the active batches in
    consecutive groups of [slots]. This file proves the index facts of that packing (every
    published index is an active output, a tile publishes each of its outputs once, and every
    active output belongs to exactly one tile and slot) and the run results of the generalized
    machine (Tf32ConvRuns) for it.

    Every active slot reads its own pair's operands, so each of its scalar outputs is the native
    chain of the one-slot tile of that pair in the generalized machine on [tgk_unit_geometry]
    ([tgk_chain_unit]); the per-output error of Tf32ConvNumerics applies unchanged.

    Progress uses a proof device that is not a kernel: [tgk_step_guarded], the packed tiles with the
    generalized machine's guard and declared-source fallback. Its runs exist for every caller; when
    every weight and input word is small (as the value premises give) its guard holds on every tile
    and its steps and runs are those of the packed machine ([tgk_run_discharged]). *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32ConvPacked.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaChain Tf32MmaOutput Tf32MmaRuns.
From Kcert.Analyses.tf32conv Require Import Tf32ConvShape Tf32ConvOutput Tf32ConvRuns Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics.
Import ListNotations.
Open Scope nat_scope.

(** ** One output as a one-slot tile of the generalized machine *)
Definition tgk_unit_geometry : tg_geometry := {|tg_mblock:=16;tg_slots:=8;tg_cols:=1;tg_trows:=1|}.
Lemma tgk_unit_geometry_valid : forall s,tg_geometry_validb s tgk_unit_geometry=true.
Proof. reflexivity. Qed.
(** The unit tile of pair [(b, p)]: channel block 0 of position [p] of batch [b]. *)
Definition tgk_unit_tile s b p := (b*tg_out_plane s+p)*tg_mblocks s tgk_unit_geometry.

Lemma tgk_unit_tile_facts : forall s b p,tg_shape_validb s=true -> p<tg_out_plane s ->
  tg_slot_activeb s tgk_unit_geometry (tgk_unit_tile s b p) 0=true /\
  tg_tile_batch s tgk_unit_geometry (tgk_unit_tile s b p)=b /\
  tg_slot_position s tgk_unit_geometry (tgk_unit_tile s b p) 0=p.
Proof.
  intros s b p Valid P.
  pose proof (tg_shape_validb_facts s Valid) as Shape.
  destruct (tg_out_positive s Shape) as [D0 [H0 W0]].
  pose proof (tgs_oc _ Shape) as Oc.
  set (MB:=tg_mblocks s tgk_unit_geometry).
  assert (Mp:0<MB) by (unfold MB,tg_mblocks;cbn [tg_mblock tgk_unit_geometry];apply Nat.div_str_pos;lia).
  set (OP:=tg_out_plane s) in *.
  assert (Tpb:tg_tiles_per_batch s tgk_unit_geometry=OP).
  { unfold tg_tiles_per_batch,tg_row_tiles,tg_col_tiles,OP,tg_out_plane;cbn [tg_cols tg_trows tgk_unit_geometry].
    rewrite !Nat.add_sub,!Nat.div_1_r;reflexivity. }
  assert (Rest:tg_tile_rest s tgk_unit_geometry (tgk_unit_tile s b p)=b*OP+p).
  { unfold tg_tile_rest,tgk_unit_tile;fold MB OP;apply Nat.div_mul;lia. }
  assert (Ct:tg_col_tiles s tgk_unit_geometry=tg_out_w s).
  { unfold tg_col_tiles;cbn [tg_cols tgk_unit_geometry];rewrite Nat.add_sub,Nat.div_1_r;reflexivity. }
  assert (Rt:tg_row_tiles s tgk_unit_geometry=tg_out_h s).
  { unfold tg_row_tiles;cbn [tg_trows tgk_unit_geometry];rewrite Nat.add_sub,Nat.div_1_r;reflexivity. }
  assert (Batch:tg_tile_batch s tgk_unit_geometry (tgk_unit_tile s b p)=b).
  { unfold tg_tile_batch;rewrite Rest,Tpb;apply (tc_div_eq _ _ _ p);lia. }
  assert (Mod:tg_tile_rest s tgk_unit_geometry (tgk_unit_tile s b p) mod tg_tiles_per_batch s tgk_unit_geometry=p).
  { rewrite Rest,Tpb;apply (tc_mod_eq _ _ b);lia. }
  assert (Cs:tg_tile_cseg s tgk_unit_geometry (tgk_unit_tile s b p)=p mod tg_out_w s).
  { unfold tg_tile_cseg;rewrite Mod,Ct;reflexivity. }
  assert (Rg:tg_tile_rgroup s tgk_unit_geometry (tgk_unit_tile s b p)=(p/tg_out_w s) mod tg_out_h s).
  { unfold tg_tile_rgroup;rewrite Mod,Ct,Rt;reflexivity. }
  assert (Pd:tg_tile_plane s tgk_unit_geometry (tgk_unit_tile s b p)=(p/tg_out_w s)/tg_out_h s).
  { unfold tg_tile_plane;rewrite Mod,Ct,Rt;reflexivity. }
  split;[|split;[exact Batch|]].
  - unfold tg_slot_activeb;rewrite Rg,Cs;cbn [tg_cols tg_trows tgk_unit_geometry].
    rewrite Nat.div_1_r,Nat.mod_1_r,!Nat.mul_1_r,!Nat.add_0_r.
    apply Bool.andb_true_iff;split;[apply Bool.andb_true_iff;split|];apply Nat.ltb_lt;
      [lia|apply Nat.mod_upper_bound;lia|apply Nat.mod_upper_bound;lia].
  - unfold tg_slot_position;rewrite Pd,Rg,Cs;cbn [tg_cols tg_trows tgk_unit_geometry].
    rewrite Nat.div_1_r,Nat.mod_1_r,!Nat.mul_1_r,!Nat.add_0_r.
    pose proof (Nat.div_mod (p/tg_out_w s) (tg_out_h s) ltac:(lia)).
    pose proof (Nat.div_mod p (tg_out_w s) ltac:(lia)).
    nia.
Qed.

(** ** The fragment layout of a packed tile *)
Definition tgk_right_words s g rows (x:nat->Z) tile n st :=
  map (fun k=>if tgk_slot_activeb s g rows tile n then
    tg_b_word s x (tgk_slot_batch s g tile n) (tgk_slot_position s g tile n) (8*st+k) else 0%Z) (seq 0 8).
Theorem tgk_step_input_exact : forall s g rows w x tile m0 n0 st seed row col,row<16 -> col<8 ->
  tgk_step_input s g rows w x tile m0 n0 st seed row col=
  {|mma_tf32_left:=tg_left_words s w (m0+row) st;mma_tf32_right:=tgk_right_words s g rows x tile (n0+col) st;
    mma_tf32_accumulator:=seed|}.
Proof.
  intros s g rows w x tile m0 n0 st seed row col Row Col.
  pose proof (f_equal mma_tf32_left (tg_step_input_exact s tgk_unit_geometry w x 0 m0 n0 st seed row col Row Col)) as Left.
  unfold tg_step_input,ptx_mma_input in Left;cbn [mma_tf32_left] in Left.
  unfold tgk_step_input,ptx_mma_input;f_equal;[exact Left|].
  unfold tgk_right_words;apply map_ext_in;intros k Hk;apply in_seq in Hk.
  unfold tgk_b_register,ptx_b_lane,ptx_b_register.
  pose proof (Nat.div_mod k 4 ltac:(lia));pose proof (Nat.mod_upper_bound k 4 ltac:(lia)).
  rewrite (tc_div_eq (col*4+k mod 4) 4 col (k mod 4)) by lia.
  rewrite (tc_mod_eq (col*4+k mod 4) 4 col (k mod 4)) by lia.
  replace (8*st+k mod 4+4*(k/4)) with (8*st+k) by lia;reflexivity.
Qed.

(** A chain of an active packed slot is the chain of its pair's unit tile. *)
Lemma tgk_chain_unit : forall native s g rows w x tile m0 n0 row col t1,row<16 -> col<8 ->
  (forall st,tgk_right_words s g rows x tile (n0+col) st=tg_right_words s tgk_unit_geometry x t1 0 st) ->
  forall steps seed final,
  tgk_native_chain native s g rows w x tile m0 n0 row col steps seed final <->
  tg_native_chain native s tgk_unit_geometry w x t1 m0 0 row 0 steps seed final.
Proof.
  intros native s g rows w x tile m0 n0 row col t1 Row Col Words.
  assert (Same:forall st seed,tgk_step_input s g rows w x tile m0 n0 st seed row col=
    tg_step_input s tgk_unit_geometry w x t1 m0 0 st seed row 0).
  { intros st seed;rewrite tgk_step_input_exact,tg_step_input_exact by lia;rewrite Words;reflexivity. }
  intros steps;induction steps as [|st rest IH];intros seed final;split;intros Chain;inversion Chain;subst.
  - constructor.
  - constructor.
  - econstructor;[rewrite <-Same;eassumption|apply IH;eassumption].
  - econstructor;[rewrite Same;eassumption|apply IH;eassumption].
Qed.

Lemma tgk_unit_words : forall s g rows x tile n st,tg_shape_validb s=true -> tgk_slot_activeb s g rows tile n=true ->
  0<tg_out_plane s ->
  tgk_right_words s g rows x tile n st=
  tg_right_words s tgk_unit_geometry x (tgk_unit_tile s (tgk_slot_batch s g tile n) (tgk_slot_position s g tile n)) 0 st.
Proof.
  intros s g rows x tile n st Valid Active OP.
  destruct (tgk_unit_tile_facts s (tgk_slot_batch s g tile n) (tgk_slot_position s g tile n) Valid
    ltac:(apply Nat.mod_upper_bound;lia)) as [A [B P]].
  unfold tgk_right_words,tg_right_words;rewrite Active,A,B,P;reflexivity.
Qed.

(** ** The proof device: the packed tiles with a guard and the declared-source fallback
    The guard of a packed tile: every weight word, and the guard of the unit tile of every active slot. *)
Definition tgk_guardb s g rows w x t :=
  forallb (fun index=>tc_okb (w index)) (seq 0 (tg_out_channels s*tg_terms s)) &&
  forallb (fun n=>if tgk_slot_activeb s g rows t n then
    tg_guardb s tgk_unit_geometry w x (tgk_unit_tile s (tgk_slot_batch s g t n) (tgk_slot_position s g t n)) else true)
    (seq 0 (tg_slots g)).
Definition tgk_tile_values_guarded native s g rows w x e t (value:nat->nat->Z) : Prop :=
  forall m n,m<tg_mblock g -> n<tg_slots g -> tgk_slot_activeb s g rows t n=true ->
    tgk_tile_channel s g t m<tg_out_channels s ->
    tgk_slot_batch s g t n*tg_out_channels s+tgk_tile_channel s g t m<rows ->
    let oc:=tgk_tile_channel s g t m in
    if tgk_guardb s g rows w x t then
      exists chain,tgk_native_chain native s g rows w x t (16*(oc/16)) (8*(n/8)) (oc mod 16) (n mod 8)
        (seq 0 (tg_steps s)) 0%Z chain /\ value m n=tg_epilogue s e oc chain
    else value m n=tg_source_value s w x e (tgk_slot_batch s g t n) oc (tgk_slot_position s g t n).
Inductive tgk_step_guarded native s g rows grid w x e : nat -> tg_state -> tg_state -> Prop :=
| TgkGuardedStep : forall bid state value,
    bid<grid ->
    let t:=tc_block_tile grid bid (tg_progress state bid) in
    t<tgk_tiles s g rows ->
    tgk_tile_values_guarded native s g rows w x e t value ->
    tgk_step_guarded native s g rows grid w x e bid state
      {|tg_progress:=tg_set_progress (tg_progress state) bid (S (tg_progress state bid));
        tg_log:=rev (tgk_tile_outputs s g rows t value)++tg_log state|}.
Inductive tgk_run_guarded native s g rows grid w x e : list nat -> tg_state -> tg_state -> Prop :=
| TgkGuardedRunDone : forall state,tgk_run_guarded native s g rows grid w x e [] state state
| TgkGuardedRunStep : forall action actions state middle final,
    tgk_step_guarded native s g rows grid w x e action state middle ->
    tgk_run_guarded native s g rows grid w x e actions middle final ->
    tgk_run_guarded native s g rows grid w x e (action::actions) state final.

Section Discharged.
Variables (native:mma_tf32_dot->Z->Prop) (s:tg_shape) (g:tg_geometry) (rows grid:nat) (w x e:nat->Z).
Hypotheses (W:tc_words_small w) (X:tc_words_small x) (Wn:tc_words_normal w) (Xn:tc_words_normal x).
Lemma tgk_guard_discharged : forall t,tgk_guardb s g rows w x t=true.
Proof.
  intros t;unfold tgk_guardb;apply Bool.andb_true_iff;split;[apply forallb_forall;intros;unfold tc_okb;rewrite W,Wn;reflexivity|].
  apply forallb_forall;intros n _.
  destruct (tgk_slot_activeb s g rows t n);[apply tg_guard_discharged;assumption|reflexivity].
Qed.
Theorem tgk_tile_values_discharged : forall t value,
  tgk_tile_values_guarded native s g rows w x e t value <-> tgk_tile_values native s g rows w x e t value.
Proof.
  intros t value;unfold tgk_tile_values_guarded,tgk_tile_values;rewrite tgk_guard_discharged;tauto.
Qed.
Theorem tgk_step_discharged : forall action state next,
  tgk_step_guarded native s g rows grid w x e action state next <-> tgk_step native s g rows grid w x e action state next.
Proof.
  intros action state next;split;intros Step;destruct Step as [bid state value Bid t Tile Values].
  - apply TgkStep;[exact Bid|exact Tile|apply tgk_tile_values_discharged;exact Values].
  - apply TgkGuardedStep;[exact Bid|exact Tile|apply tgk_tile_values_discharged;exact Values].
Qed.
Theorem tgk_run_discharged : forall actions state final,
  tgk_run_guarded native s g rows grid w x e actions state final <-> tgk_run native s g rows grid w x e actions state final.
Proof.
  intros actions;induction actions as [|action rest IH];intros state final;split;intros Run;inversion Run;subst.
  - apply TgkRunDone.
  - apply TgkGuardedRunDone.
  - eapply TgkRunStep;[apply tgk_step_discharged;eassumption|apply IH;eassumption].
  - eapply TgkGuardedRunStep;[apply tgk_step_discharged;eassumption|apply IH;eassumption].
Qed.
End Discharged.

(** A generic injectivity criterion for the outputs of a tile. *)
Lemma tgk_nodup_pairs : forall (keep:nat->nat->bool) (index:nat->nat->nat) (value:nat->nat->Z) M N,
  (forall m m' n n',m<M -> m'<M -> n<N -> n'<N -> keep m n=true -> keep m' n'=true -> index m n=index m' n' -> m=m' /\ n=n') ->
  NoDup (map fst (flat_map (fun m=>flat_map (fun n=>if keep m n then [(index m n,value m n)] else []) (seq 0 N)) (seq 0 M))).
Proof.
  intros keep index value M N Inj.
  assert (Member:forall m ns i,In i (map fst (flat_map (fun n=>if keep m n then [(index m n,value m n)] else []) ns)) ->
    exists n,In n ns /\ keep m n=true /\ i=index m n).
  { intros m ns i H;apply in_map_iff in H as [[i' v] [E H]];cbn in E;subst i'.
    apply in_flat_map in H as [n [Hn H]];destruct (keep m n) eqn:K;[|contradiction].
    destruct H as [H|[]];injection H as <- _;exists n;tauto. }
  assert (Inner:forall m ns,m<M -> NoDup ns -> (forall n,In n ns -> n<N) ->
    NoDup (map fst (flat_map (fun n=>if keep m n then [(index m n,value m n)] else []) ns))).
  { intros m ns Mm;induction ns as [|n ns IH];intros Nd Bnd;[constructor|].
    inversion Nd as [|? ? NotIn Nd'];subst;cbn [flat_map];rewrite map_app.
    destruct (keep m n) eqn:K;cbn [map app];[|apply IH;[exact Nd'|intros;apply Bnd;right;assumption]].
    constructor;[|apply IH;[exact Nd'|intros;apply Bnd;right;assumption]].
    intros H;destruct (Member m ns _ H) as [n' [In' [K' E]]].
    destruct (Inj m m n n' Mm Mm (Bnd n (or_introl eq_refl)) (Bnd n' (or_intror In')) K K' E) as [_ ->];contradiction. }
  assert (Outer:forall ms,NoDup ms -> (forall m,In m ms -> m<M) ->
    NoDup (map fst (flat_map (fun m=>flat_map (fun n=>if keep m n then [(index m n,value m n)] else []) (seq 0 N)) ms))).
  { induction ms as [|m ms IH];intros Nd Bnd;[constructor|].
    inversion Nd as [|? ? NotIn Nd'];subst;cbn [flat_map];rewrite map_app;apply NoDup_app.
    - apply Inner;[apply Bnd;left;reflexivity|apply seq_NoDup|intros n Hn;apply in_seq in Hn;lia].
    - apply IH;[exact Nd'|intros;apply Bnd;right;assumption].
    - intros i Here There.
      destruct (Member m _ i Here) as [n [Hn [K E1]]].
      apply tg_in_fst_flat_map in There as [m' [Hm' There]].
      destruct (Member m' _ i There) as [n' [Hn' [K' E2]]].
      apply in_seq in Hn;apply in_seq in Hn'.
      rewrite E1 in E2.
      destruct (Inj m m' n n' (Bnd m (or_introl eq_refl)) (Bnd m' (or_intror Hm')) ltac:(lia) ltac:(lia) K K' E2) as [-> _].
      contradiction. }
  apply Outer;[apply seq_NoDup|intros m Hm;apply in_seq in Hm;lia].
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
Let SL:=tg_slots g.
Let Geo:=tg_geometry_facts_hold s g grid GeometryValid GridPositive.

Lemma tgk_counts_positive : 0<OC /\ 0<OP /\ 0<MB /\ 0<SL /\ 0<tg_mblock g /\ OC<=MB*tg_mblock g.
Proof.
  destruct (tgg_mblock _ _ Geo) as [M0 [_ [E _]]];pose proof (tgg_cols _ _ Geo);pose proof (tgg_trows _ _ Geo);
    pose proof (tgg_slots _ _ Geo).
  pose proof (tgs_oc _ Shape);pose proof (tg_out_plane_positive s Shape).
  unfold OC,OP,MB,SL in *;repeat split;try nia.
Qed.

(** Coordinates of an output index: row [r = b*OC + oc], position [j], its pair [b*OP + j], and its
    tile and slot. *)
Definition tgk_out_row idx := idx/OP.
Definition tgk_out_pos idx := idx mod OP.
Definition tgk_out_channel idx := tgk_out_row idx mod OC.
Definition tgk_out_batch idx := tgk_out_row idx/OC.
Definition tgk_out_pair idx := tgk_out_batch idx*OP+tgk_out_pos idx.
Definition tgk_out_tile idx := (tgk_out_pair idx/SL)*MB+tgk_out_channel idx/tg_mblock g.
Definition tgk_out_slot idx := tgk_out_pair idx mod SL.
Definition tgk_out_m idx := tgk_out_channel idx mod tg_mblock g.
Definition tgk_out_block idx := tgk_out_tile idx mod grid.
Definition tgk_out_count idx := tgk_out_tile idx/grid.

Lemma tgk_tile_decompose : forall t,t=tgk_tile_group s g t*MB+tgk_tile_mblock s g t /\ tgk_tile_mblock s g t<MB.
Proof.
  intros t;destruct tgk_counts_positive as [_ [_ [Mp _]]].
  unfold tgk_tile_group,tgk_tile_mblock;fold MB.
  pose proof (Nat.div_mod t MB ltac:(lia));pose proof (Nat.mod_upper_bound t MB ltac:(lia));lia.
Qed.

(** The outputs of a tile, and their coordinates. *)
Lemma tgk_tile_outputs_member : forall t V idx v,
  In (idx,v) (tgk_tile_outputs s g rows t V) ->
  exists m n,m<tg_mblock g /\ n<SL /\ tgk_slot_activeb s g rows t n=true /\
  tgk_tile_channel s g t m<OC /\ tgk_slot_batch s g t n*OC+tgk_tile_channel s g t m<rows /\
  idx=tg_output_index s (tgk_slot_batch s g t n*OC+tgk_tile_channel s g t m) (tgk_slot_position s g t n) /\ v=V m n.
Proof.
  intros t V idx v Member;unfold tgk_tile_outputs in Member.
  apply in_flat_map in Member as [m [Mm Member]];apply in_seq in Mm.
  apply in_flat_map in Member as [n [Nn Member]];apply in_seq in Nn.
  destruct (tgk_slot_activeb s g rows t n && _ && Nat.ltb _ rows) eqn:Active;[|contradiction].
  apply Bool.andb_true_iff in Active as [Active Ar];apply Bool.andb_true_iff in Active as [An Ac].
  apply Nat.ltb_lt in Ar,Ac.
  destruct Member as [Same|[]];injection Same as <- <-.
  exists m,n;repeat split;try lia;assumption.
Qed.
Lemma tgk_tile_outputs_coordinates : forall t V idx v,
  In (idx,v) (tgk_tile_outputs s g rows t V) ->
  idx<rows*OP /\ tgk_out_tile idx=t /\ v=V (tgk_out_m idx) (tgk_out_slot idx).
Proof.
  intros t V idx v Member.
  destruct (tgk_tile_outputs_member t V idx v Member) as [m [n [M [N [A [Ch [Ar [Idx Val]]]]]]]].
  destruct tgk_counts_positive as [OC0 [OP0 [Mp [Sp [Mb0 _]]]]].
  destruct (tgk_tile_decompose t) as [Dt Tm].
  set (q:=tgk_slot_pair s g t n).
  set (b:=tgk_slot_batch s g t n) in *;set (p:=tgk_slot_position s g t n) in *;set (oc:=tgk_tile_channel s g t m) in *.
  assert (Pl:p<OP) by (unfold p,tgk_slot_position;apply Nat.mod_upper_bound;lia).
  assert (Q:q=b*OP+p) by (unfold b,p,tgk_slot_batch,tgk_slot_position;fold q OP;pose proof (Nat.div_mod q OP ltac:(lia));lia).
  unfold tg_output_index in Idx;fold OP in Idx.
  assert (Row:tgk_out_row idx=b*OC+oc) by (unfold tgk_out_row;rewrite Idx;apply (tc_div_eq _ _ _ p);lia).
  assert (Pos:tgk_out_pos idx=p) by (unfold tgk_out_pos;rewrite Idx;apply (tc_mod_eq _ _ (b*OC+oc));lia).
  assert (Cn:tgk_out_channel idx=oc) by (unfold tgk_out_channel;rewrite Row;apply (tc_mod_eq _ _ b);lia).
  assert (Bt:tgk_out_batch idx=b) by (unfold tgk_out_batch;rewrite Row;apply (tc_div_eq _ _ _ oc);lia).
  assert (Pair:tgk_out_pair idx=q) by (unfold tgk_out_pair;rewrite Bt,Pos;lia).
  assert (Qd:q=tgk_tile_group s g t*SL+n) by reflexivity.
  assert (OcM:oc/tg_mblock g=tgk_tile_mblock s g t /\ oc mod tg_mblock g=m).
  { unfold oc,tgk_tile_channel;split;[apply (tc_div_eq _ _ _ m)|apply (tc_mod_eq _ _ (tgk_tile_mblock s g t))];lia. }
  split;[rewrite Idx;nia|split].
  - unfold tgk_out_tile;rewrite Pair,Cn,(proj1 OcM).
    rewrite (tc_div_eq q SL (tgk_tile_group s g t) n) by lia;symmetry;exact Dt.
  - rewrite Val;unfold tgk_out_m,tgk_out_slot;rewrite Cn,(proj2 OcM),Pair.
    rewrite (tc_mod_eq q SL (tgk_tile_group s g t) n) by lia;reflexivity.
Qed.
Lemma tgk_tile_outputs_nodup : forall t V,NoDup (map fst (tgk_tile_outputs s g rows t V)).
Proof.
  intros t V;destruct tgk_counts_positive as [OC0 [OP0 [Mp [Sp [Mb0 _]]]]].
  unfold tgk_tile_outputs.
  apply (tgk_nodup_pairs (fun m n=>tgk_slot_activeb s g rows t n && Nat.ltb (tgk_tile_channel s g t m) (tg_out_channels s) &&
    Nat.ltb (tgk_slot_batch s g t n*tg_out_channels s+tgk_tile_channel s g t m) rows)
    (fun m n=>tg_output_index s (tgk_slot_batch s g t n*tg_out_channels s+tgk_tile_channel s g t m) (tgk_slot_position s g t n)) V).
  intros m m' n n' M M' N N' K K' Same.
  apply Bool.andb_true_iff in K as [K _];apply Bool.andb_true_iff in K as [_ C].
  apply Bool.andb_true_iff in K' as [K' _];apply Bool.andb_true_iff in K' as [_ C'].
  apply Nat.ltb_lt in C,C'.
  set (b:=tgk_slot_batch s g t n) in *;set (b':=tgk_slot_batch s g t n') in *.
  set (p:=tgk_slot_position s g t n) in *;set (p':=tgk_slot_position s g t n') in *.
  set (oc:=tgk_tile_channel s g t m) in *;set (oc':=tgk_tile_channel s g t m') in *.
  assert (Pl:p<OP) by (unfold p,tgk_slot_position;apply Nat.mod_upper_bound;lia).
  assert (Pl':p'<OP) by (unfold p',tgk_slot_position;apply Nat.mod_upper_bound;lia).
  unfold tg_output_index in Same;fold OP in Same;fold OC in C,C',Same.
  assert (D:=f_equal (fun i=>i/OP) Same);assert (Mo:=f_equal (fun i=>i mod OP) Same);cbn beta in D,Mo.
  rewrite (tc_div_eq _ OP (b*OC+oc) p),(tc_div_eq _ OP (b'*OC+oc') p') in D by lia.
  rewrite (tc_mod_eq _ OP (b*OC+oc) p),(tc_mod_eq _ OP (b'*OC+oc') p') in Mo by lia.
  assert (Bc:=f_equal (fun i=>i/OC) D);assert (Oc:=f_equal (fun i=>i mod OC) D);cbn beta in Bc,Oc.
  rewrite (tc_div_eq _ OC b oc),(tc_div_eq _ OC b' oc') in Bc by lia.
  rewrite (tc_mod_eq _ OC b oc),(tc_mod_eq _ OC b' oc') in Oc by lia.
  split;[unfold oc,oc',tgk_tile_channel in Oc;lia|].
  assert (Q:tgk_slot_pair s g t n=tgk_slot_pair s g t n').
  { pose proof (Nat.div_mod (tgk_slot_pair s g t n) OP ltac:(lia)).
    pose proof (Nat.div_mod (tgk_slot_pair s g t n') OP ltac:(lia)).
    unfold b,b',p,p',tgk_slot_batch,tgk_slot_position in Bc,Mo;fold OP in Bc,Mo;nia. }
  unfold tgk_slot_pair in Q;lia.
Qed.

(** Every active output belongs to a tile and is published by it. *)
Lemma tgk_tile_outputs_complete : forall idx V,idx<rows*OP ->
  tgk_out_tile idx<tgk_tiles s g rows /\
  In (idx,V (tgk_out_m idx) (tgk_out_slot idx)) (tgk_tile_outputs s g rows (tgk_out_tile idx) V).
Proof.
  intros idx V Bound.
  destruct tgk_counts_positive as [OC0 [OP0 [Mp [Sp [Mb0 Cover]]]]].
  set (r:=tgk_out_row idx);set (j:=tgk_out_pos idx).
  assert (Idx:idx=r*OP+j) by (unfold r,j,tgk_out_row,tgk_out_pos;pose proof (Nat.div_mod idx OP ltac:(lia));lia).
  assert (Jl:j<OP) by (unfold j,tgk_out_pos;apply Nat.mod_upper_bound;lia).
  assert (Rl:r<rows) by (unfold r,tgk_out_row;apply Nat.Div0.div_lt_upper_bound;lia).
  set (b:=tgk_out_batch idx);set (oc:=tgk_out_channel idx).
  assert (Rd:r=b*OC+oc) by (unfold b,oc,tgk_out_batch,tgk_out_channel;fold r;pose proof (Nat.div_mod r OC ltac:(lia));lia).
  assert (Ocl:oc<OC) by (unfold oc,tgk_out_channel;apply Nat.mod_upper_bound;lia).
  set (mb:=oc/tg_mblock g);set (m:=tgk_out_m idx).
  assert (Od:oc=mb*tg_mblock g+m) by (unfold mb,m,tgk_out_m;fold oc;pose proof (Nat.div_mod oc (tg_mblock g) ltac:(lia));lia).
  assert (Ml:m<tg_mblock g) by (unfold m,tgk_out_m;apply Nat.mod_upper_bound;lia).
  assert (Mbl:mb<MB) by (unfold mb;apply Nat.Div0.div_lt_upper_bound;nia).
  assert (Bl:b<tg_active_batches s rows).
  { unfold tg_active_batches;fold OC;apply (Nat.lt_le_trans _ ((r+OC)/OC));
      [rewrite (tc_div_eq (r+OC) OC (b+1) oc) by lia;lia|apply Nat.Div0.div_le_mono;lia]. }
  set (q:=tgk_out_pair idx).
  assert (Qd:q=b*OP+j) by reflexivity.
  assert (Ql:q<tgk_pairs s rows).
  { unfold tgk_pairs;fold OP;assert ((b+1)*OP<=tg_active_batches s rows*OP) by (apply Nat.mul_le_mono_r;lia);nia. }
  set (grp:=q/SL);set (n:=tgk_out_slot idx).
  assert (Q:q=grp*SL+n) by (unfold grp,n,tgk_out_slot;fold q;pose proof (Nat.div_mod q SL ltac:(lia));lia).
  assert (Nl:n<SL) by (unfold n,tgk_out_slot;apply Nat.mod_upper_bound;lia).
  assert (Gl:grp+1<=tgk_groups s g rows).
  { unfold tgk_groups;fold SL;apply Nat.div_le_lower_bound;[lia|nia]. }
  assert (Tile:tgk_out_tile idx=grp*MB+mb) by reflexivity.
  split;[rewrite Tile;unfold tgk_tiles;fold MB;nia|].
  set (t:=tgk_out_tile idx) in *.
  assert (TMb:tgk_tile_mblock s g t=mb) by (unfold tgk_tile_mblock;fold MB;rewrite Tile;apply (tc_mod_eq _ _ grp);lia).
  assert (TG:tgk_tile_group s g t=grp) by (unfold tgk_tile_group;fold MB;rewrite Tile;apply (tc_div_eq _ _ _ mb);lia).
  assert (Pair:tgk_slot_pair s g t n=q) by (unfold tgk_slot_pair;rewrite TG;fold SL;lia).
  assert (Active:tgk_slot_activeb s g rows t n=true) by (unfold tgk_slot_activeb;rewrite Pair;apply Nat.ltb_lt,Ql).
  assert (SB:tgk_slot_batch s g t n=b) by (unfold tgk_slot_batch;rewrite Pair;fold OP;apply (tc_div_eq _ _ _ j);lia).
  assert (SP:tgk_slot_position s g t n=j) by (unfold tgk_slot_position;rewrite Pair;fold OP;apply (tc_mod_eq _ _ b);lia).
  assert (Ch:tgk_tile_channel s g t m=oc) by (unfold tgk_tile_channel;rewrite TMb;lia).
  unfold tgk_tile_outputs.
  apply in_flat_map;exists m;split;[apply in_seq;lia|].
  apply in_flat_map;exists n;split;[apply in_seq;lia|].
  rewrite Active,Ch,SB,SP;fold OC.
  replace (b*OC+oc) with r by lia.
  apply Nat.ltb_lt in Rl as Rl';rewrite Rl';apply Nat.ltb_lt in Ocl as Ocl';rewrite Ocl';cbn [andb].
  left;f_equal;unfold tg_output_index;fold OP;lia.
Qed.

(** ** Reachable states of the device *)
Record tgk_run_inv (state:tg_state) : Prop := {
  tgki_outside:forall bid,~bid<grid -> tg_progress state bid=0;
  tgki_bound:forall bid,bid<grid -> tg_progress state bid<=tgk_block_count s g rows grid bid;
  tgki_nodup:NoDup (map fst (tg_log state));
  tgki_sound:forall idx v,In (idx,v) (tg_log state) -> idx<rows*OP /\
    tgk_out_count idx<tg_progress state (tgk_out_block idx) /\
    exists V,tgk_tile_values_guarded native s g rows w x e (tgk_out_tile idx) V /\ v=V (tgk_out_m idx) (tgk_out_slot idx);
  tgki_complete:forall idx,idx<rows*OP -> tgk_out_count idx<tg_progress state (tgk_out_block idx) ->
    exists v,In (idx,v) (tg_log state)}.
Lemma tgk_initial_inv : tgk_run_inv tg_initial.
Proof. constructor;cbn;intros;try lia;try constructor;try contradiction. Qed.

Lemma tgk_block_tile_block : forall bid c,bid<grid -> (tc_block_tile grid bid c) mod grid=bid /\ (tc_block_tile grid bid c)/grid=c.
Proof. intros bid c B;unfold tc_block_tile;split;[apply (tc_mod_eq _ _ c bid)|apply (tc_div_eq _ _ c bid)];lia. Qed.
Lemma tgk_block_count_bound : forall bid c,bid<grid -> tc_block_tile grid bid c<tgk_tiles s g rows -> c<tgk_block_count s g rows grid bid.
Proof.
  intros bid c B T;unfold tgk_block_count,tc_block_tile in *.
  destruct (Nat.ltb_spec bid (tgk_tiles s g rows));[|lia].
  apply (Nat.lt_le_trans _ ((c*grid+grid)/grid));[rewrite (Nat.div_add_l c grid grid) by lia;rewrite Nat.div_same by lia;lia|].
  apply Nat.Div0.div_le_mono;lia.
Qed.
Lemma tgk_out_block_bound : forall idx,tgk_out_block idx<grid.
Proof. intros;apply Nat.mod_upper_bound;lia. Qed.
Lemma tgk_out_tile_decomposition : forall idx,tc_block_tile grid (tgk_out_block idx) (tgk_out_count idx)=tgk_out_tile idx.
Proof. intros;unfold tc_block_tile,tgk_out_block,tgk_out_count;pose proof (Nat.div_mod (tgk_out_tile idx) grid ltac:(lia));lia. Qed.

Theorem tgk_step_inv : forall action state next,tgk_run_inv state ->
  tgk_step_guarded native s g rows grid w x e action state next -> tgk_run_inv next.
Proof.
  intros action state next Inv Step;destruct Step as [bid state V B t Tile Values].
  set (c:=tg_progress state bid) in *.
  destruct (tgk_block_tile_block bid c B) as [TB TC];fold t in TB,TC.
  assert (CB:c<tgk_block_count s g rows grid bid) by (apply tgk_block_count_bound;assumption).
  assert (Prog:forall bid',tg_set_progress (tg_progress state) bid (S c) bid'=
    if Nat.eqb bid' bid then S c else tg_progress state bid') by reflexivity.
  constructor;cbn [tg_progress tg_log].
  - intros bid' Out;rewrite Prog;destruct (Nat.eqb_spec bid' bid) as [E|N];[rewrite E in Out;contradiction|apply (tgki_outside _ Inv);assumption].
  - intros bid' B';rewrite Prog;destruct (Nat.eqb_spec bid' bid) as [E|N];[rewrite E;lia|apply (tgki_bound _ Inv);assumption].
  - rewrite map_app,map_rev;apply NoDup_app.
    + apply NoDup_rev,tgk_tile_outputs_nodup.
    + apply (tgki_nodup _ Inv).
    + intros idx Fresh Old.
      apply in_rev in Fresh;apply in_map_iff in Fresh as [[i v] [E Fresh]];cbn in E;subst i.
      apply in_map_iff in Old as [[i v'] [E Old]];cbn in E;subst i.
      destruct (tgk_tile_outputs_coordinates t V idx v Fresh) as [_ [OT _]].
      destruct (tgki_sound _ Inv idx v' Old) as [_ [Count _]].
      unfold tgk_out_block,tgk_out_count in Count;rewrite OT,TB,TC in Count;lia.
  - intros idx v Member;apply in_app_or in Member as [Fresh|Old].
    + apply in_rev in Fresh.
      destruct (tgk_tile_outputs_coordinates t V idx v Fresh) as [Bound [OT Val]].
      split;[exact Bound|split].
      * rewrite Prog;unfold tgk_out_block,tgk_out_count;rewrite OT,TB,TC,Nat.eqb_refl;lia.
      * exists V;rewrite OT;split;[exact Values|exact Val].
    + destruct (tgki_sound _ Inv idx v Old) as [Bound [Count Rel]];split;[exact Bound|split;[|exact Rel]].
      rewrite Prog;destruct (Nat.eqb_spec (tgk_out_block idx) bid) as [E|N];[|exact Count].
      rewrite E in Count;fold c in Count;lia.
  - intros idx Bound Count;rewrite Prog in Count.
    destruct (Nat.eqb_spec (tgk_out_block idx) bid) as [E|N].
    + destruct (Nat.eq_dec (tgk_out_count idx) c) as [Same|Other].
      * destruct (tgk_tile_outputs_complete idx V Bound) as [_ Member].
        assert (OT:tgk_out_tile idx=t) by (rewrite <-tgk_out_tile_decomposition,E,Same;reflexivity).
        rewrite OT in Member;exists (V (tgk_out_m idx) (tgk_out_slot idx));apply in_or_app;left;apply (proj1 (in_rev _ _)),Member.
      * destruct (tgki_complete _ Inv idx Bound) as [v Old];[rewrite E;fold c;lia|].
        exists v;apply in_or_app;right;exact Old.
    + destruct (tgki_complete _ Inv idx Bound Count) as [v Old];exists v;apply in_or_app;right;exact Old.
Qed.
Theorem tgk_run_inv_preserved : forall actions state final,tgk_run_inv state ->
  tgk_run_guarded native s g rows grid w x e actions state final -> tgk_run_inv final.
Proof. intros actions state final Inv Run;induction Run;[exact Inv|apply IHRun;eapply tgk_step_inv;eassumption]. Qed.

(** A finished state publishes every active output exactly once. *)
Theorem tgk_finished_permutation : forall state,tgk_run_inv state -> tgk_finished s g rows grid state ->
  Permutation (map fst (tg_log state)) (seq 0 (rows*OP)).
Proof.
  intros state Inv Done;apply NoDup_Permutation;[apply (tgki_nodup _ Inv)|apply seq_NoDup|].
  intros idx;split.
  - intros Member;apply in_map_iff in Member as [[i v] [E Member]];cbn in E;subst i.
    destruct (tgki_sound _ Inv idx v Member) as [Bound _];apply in_seq;lia.
  - intros Member;apply in_seq in Member as [_ Bound];cbn in Bound.
    destruct (tgk_tile_outputs_complete idx (fun _ _=>0%Z) Bound) as [Tile _].
    rewrite <-tgk_out_tile_decomposition in Tile.
    pose proof (tgk_block_count_bound _ _ (tgk_out_block_bound idx) Tile) as CB.
    rewrite <-(Done (tgk_out_block idx) (tgk_out_block_bound idx)) in CB.
    destruct (tgki_complete _ Inv idx Bound CB) as [v Member];apply in_map_iff;exists (idx,v);split;[reflexivity|exact Member].
Qed.

(** ** Progress under the device premises *)
(** The device premises of an admissible TF32 m16n8k8 profile (#561). *)
Variable params:mma_tf32_parameters.
Hypothesis Admissible:tc_profile_admissible params.
Hypothesis Conforming:mma_tf32_numerical_conformance params native.
Hypothesis Responds:mma_tf32_native_responds_at params native.
Hypothesis WeightsValid:tc_words_valid w.
Hypothesis InputsValid:tc_words_valid x.
Hypothesis WeightsNormal:tc_words_normal w.
Hypothesis InputsNormal:tc_words_normal x.

Lemma tgk_unit_guard : forall t n,tgk_guardb s g rows w x t=true -> n<SL -> tgk_slot_activeb s g rows t n=true ->
  tg_guardb s tgk_unit_geometry w x (tgk_unit_tile s (tgk_slot_batch s g t n) (tgk_slot_position s g t n))=true.
Proof.
  intros t n Guard N A;unfold tgk_guardb in Guard;apply Bool.andb_true_iff in Guard as [_ Guard].
  rewrite forallb_forall in Guard.
  specialize (Guard n ltac:(apply in_seq;lia));rewrite A in Guard;exact Guard.
Qed.
Lemma tgk_guard_weights : forall t oc k,tgk_guardb s g rows w x t=true -> oc<tg_out_channels s -> k<tg_terms s ->
  tc_okb (w (tg_weight_index s oc k))=true.
Proof.
  intros t oc k Guard Oc K;unfold tgk_guardb in Guard;apply Bool.andb_true_iff in Guard as [Weights _].
  rewrite forallb_forall in Weights;apply Weights,in_seq.
  pose proof (tg_weight_index_bound s (tg_shape_validb_facts s ShapeValid) oc k Oc K);lia.
Qed.

Theorem tgk_values_exist : forall t,exists V,tgk_tile_values_guarded native s g rows w x e t V.
Proof.
  intros t;unfold tgk_tile_values_guarded.
  destruct tgk_counts_positive as [OC0 [OP0 [Mp [Sp [Mb0 _]]]]].
  destruct (tgk_guardb s g rows w x t) eqn:Guard.
  - destruct (tc_finite_choice (fun m n v=>tgk_slot_activeb s g rows t n=true -> tgk_tile_channel s g t m<OC ->
      tgk_native_chain native s g rows w x t (16*(tgk_tile_channel s g t m/16)) (8*(n/8)) (tgk_tile_channel s g t m mod 16)
        (n mod 8) (seq 0 (tg_steps s)) 0%Z v) (tg_mblock g) (tg_slots g)) as [V HV].
    + intros m n M N.
      destruct (tgk_slot_activeb s g rows t n) eqn:A;[|exists 0%Z;intros Abs;discriminate].
      set (oc:=tgk_tile_channel s g t m).
      destruct (Nat.ltb_spec oc OC) as [Ch|Ch];[|exists 0%Z;intros _ Abs;lia].
      set (t1:=tgk_unit_tile s (tgk_slot_batch s g t n) (tgk_slot_position s g t n)).
      destruct (tgk_unit_tile_facts s (tgk_slot_batch s g t n) (tgk_slot_position s g t n) ShapeValid
        ltac:(apply Nat.mod_upper_bound;lia)) as [UA _];fold t1 in UA.
      pose proof (tgk_unit_guard t n Guard N A) as UG;fold t1 in UG.
      destruct (tg_guarded_output_exists_at s tgk_unit_geometry w x t1 (16*(oc/16)) 0 (oc mod 16) 0 ShapeValid WeightsValid
        InputsValid UG ltac:(apply Nat.mod_upper_bound;lia) ltac:(lia)
        ltac:(pose proof (Nat.div_mod oc 16 ltac:(lia));unfold OC in Ch;lia) ltac:(cbn;lia) UA ltac:(cbn;lia)
        ltac:(replace (16*(oc/16)+oc mod 16) with oc by (pose proof (Nat.div_mod oc 16 ltac:(lia));lia);
          intros k K;apply (tgk_guard_weights t);[exact Guard|exact Ch|exact K])
        params Admissible native Conforming Responds) as [v Chain].
      exists v;intros _ _.
      assert (En:8*(n/8)+n mod 8=n) by (pose proof (Nat.div_mod n 8 ltac:(lia));lia).
      apply (proj2 (tgk_chain_unit native s g rows w x t (16*(oc/16)) (8*(n/8)) (oc mod 16) (n mod 8) t1
        ltac:(apply Nat.mod_upper_bound;lia) ltac:(apply Nat.mod_upper_bound;lia)
        ltac:(intros st;rewrite En;apply tgk_unit_words;assumption) _ _ _)).
      exact Chain.
    + exists (fun m n=>tg_epilogue s e (tgk_tile_channel s g t m) (V m n));intros m n M N A Ac Ar;exists (V m n);
        split;[apply HV;assumption|reflexivity].
  - exists (fun m n=>tg_source_value s w x e (tgk_slot_batch s g t n) (tgk_tile_channel s g t m) (tgk_slot_position s g t n)).
    intros;reflexivity.
Qed.

Lemma tgk_count_tile : forall bid c,bid<grid -> c<tgk_block_count s g rows grid bid -> tc_block_tile grid bid c<tgk_tiles s g rows.
Proof.
  intros bid c B C;unfold tgk_block_count,tc_block_tile in *.
  destruct (Nat.ltb_spec bid (tgk_tiles s g rows)) as [T|T];[|lia].
  assert (c*grid<=tgk_tiles s g rows-bid+grid-1-grid).
  { assert (c+1<=(tgk_tiles s g rows-bid+grid-1)/grid) by lia.
    assert ((c+1)*grid<=(tgk_tiles s g rows-bid+grid-1)/grid*grid) by (apply Nat.mul_le_mono_r;lia).
    pose proof (Nat.div_mod (tgk_tiles s g rows-bid+grid-1) grid ltac:(lia)).
    pose proof (Nat.mod_upper_bound (tgk_tiles s g rows-bid+grid-1) grid ltac:(lia));nia. }
  lia.
Qed.
Theorem tgk_maximal_finished : forall state,tgk_run_inv state ->
  (forall action next,~tgk_step_guarded native s g rows grid w x e action state next) -> tgk_finished s g rows grid state.
Proof.
  intros state Inv Stuck bid B.
  destruct (Nat.eq_dec (tg_progress state bid) (tgk_block_count s g rows grid bid)) as [E|N];[exact E|exfalso].
  pose proof (tgki_bound _ Inv bid B) as Bound.
  assert (Less:tg_progress state bid<tgk_block_count s g rows grid bid) by lia.
  destruct (tgk_values_exist (tc_block_tile grid bid (tg_progress state bid))) as [V Values].
  apply (Stuck bid _ (TgkGuardedStep native s g rows grid w x e bid state V B (tgk_count_tile bid _ B Less) Values)).
Qed.

Definition tgk_work state := tg_nsum grid (fun bid=>tgk_block_count s g rows grid bid-tg_progress state bid).
Lemma tgk_step_work : forall action state next,tgk_run_inv state ->
  tgk_step_guarded native s g rows grid w x e action state next -> tgk_work next<tgk_work state.
Proof.
  intros action state next Inv Step;destruct Step as [bid state V B t Tile Values];unfold tgk_work;cbn [tg_progress].
  pose proof (tgk_block_count_bound bid _ B Tile) as CB.
  apply (tg_nsum_lt grid _ _ bid);[|exact B|].
  - intros bid' B';unfold tg_set_progress;destruct (Nat.eqb_spec bid' bid) as [->|N1];lia.
  - unfold tg_set_progress;rewrite Nat.eqb_refl;lia.
Qed.
Theorem tgk_finished_run_exists : forall state,tgk_run_inv state ->
  exists actions final,tgk_run_guarded native s g rows grid w x e actions state final /\ tgk_finished s g rows grid final.
Proof.
  intros state Inv.
  remember (tgk_work state) as k eqn:Work;revert state Inv Work.
  induction k as [k IH] using (well_founded_induction lt_wf);intros state Inv Work.
  destruct (tc_all_or_open (fun bid _=>tg_progress state bid=tgk_block_count s g rows grid bid) grid 1
    (fun bid _=>Nat.eq_dec _ _)) as [All|[bid [z [B [Z Open]]]]].
  - exists [],state;split;[constructor|intros bid B;exact (All bid 0 B ltac:(lia))].
  - pose proof (tgki_bound _ Inv bid B) as Bound.
    assert (Less:tg_progress state bid<tgk_block_count s g rows grid bid) by lia.
    destruct (tgk_values_exist (tc_block_tile grid bid (tg_progress state bid))) as [V Values].
    pose proof (TgkGuardedStep native s g rows grid w x e bid state V B (tgk_count_tile bid _ B Less) Values) as Step.
    set (next:={|tg_progress:=tg_set_progress (tg_progress state) bid (S (tg_progress state bid));
      tg_log:=rev (tgk_tile_outputs s g rows (tc_block_tile grid bid (tg_progress state bid)) V)++tg_log state|}) in Step.
    destruct (IH (tgk_work next) ltac:(rewrite Work;exact (tgk_step_work _ _ _ Inv Step)) next
      (tgk_step_inv _ _ _ Inv Step) eq_refl) as [actions [final [Run Finished]]].
    exists (bid::actions),final;split;[econstructor;[exact Step|exact Run]|exact Finished].
Qed.

End Runs.

(** ** The packed machine under small words
    When every weight and input word is small, a device run is a run of the packed machine
    ([tgk_run_discharged]): a finished run of the packed machine exists, every maximal run is
    finished, and it publishes every active output once, related to its source chain. *)
Lemma tgk_finished_maximal : forall native s g rows grid w x e state,
  0<grid -> tgk_finished s g rows grid state ->
  forall action next,~tgk_step native s g rows grid w x e action state next.
Proof.
  intros native s g rows grid w x e state Grid Finished action next Step.
  inversion Step as [bid0 state0 value Bid Tile Values];subst;rename action into bid.
  pose proof (Finished bid Bid) as Count.
  set (c:=tg_progress state bid) in *.
  unfold tc_block_tile in Tile.
  assert (Less:c<tgk_block_count s g rows grid bid).
  { unfold tgk_block_count;destruct (Nat.ltb_spec bid (tgk_tiles s g rows));[|lia].
    apply (Nat.lt_le_trans _ ((c*grid+grid)/grid));[rewrite (Nat.div_add_l c grid grid) by lia;rewrite Nat.div_same by lia;lia|].
    apply Nat.Div0.div_le_mono;lia. }
  lia.
Qed.

Section Packed.
Variables (native:mma_tf32_dot->Z->Prop) (s:tg_shape) (g:tg_geometry) (rows grid:nat) (w x e:nat->Z).
Hypotheses (ShapeValid:tg_shape_validb s=true) (GeometryValid:tg_geometry_validb s g=true) (GridPositive:0<grid).
Variable params:mma_tf32_parameters.
Hypothesis Admissible:tc_profile_admissible params.
Hypotheses (Conforming:mma_tf32_numerical_conformance params native) (Responds:mma_tf32_native_responds_at params native).
Hypotheses (WeightsValid:tc_words_valid w) (InputsValid:tc_words_valid x).
Hypotheses (WeightsNormal:tc_words_normal w) (InputsNormal:tc_words_normal x).

(** A finished run of the device from the initial state exists for every caller. *)
Theorem tgk_guarded_run_exists :
  exists actions state,tgk_run_guarded native s g rows grid w x e actions tg_initial state /\ tgk_finished s g rows grid state.
Proof.
  exact (tgk_finished_run_exists native s g rows grid w x e ShapeValid GeometryValid GridPositive params Admissible Conforming Responds
    WeightsValid InputsValid tg_initial (tgk_initial_inv native s g rows grid w x e GridPositive)).
Qed.

Hypotheses (W:tc_words_small w) (X:tc_words_small x).
(** With small words a finished run of the packed machine exists ... *)
Theorem tgk_native_run_exists :
  exists actions state,tgk_run native s g rows grid w x e actions tg_initial state /\ tgk_finished s g rows grid state.
Proof.
  destruct tgk_guarded_run_exists as [actions [state [Run Done]]].
  exists actions,state;split;[apply (tgk_run_discharged native s g rows grid w x e W X WeightsNormal InputsNormal);exact Run|exact Done].
Qed.
End Packed.

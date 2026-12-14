(** Geometry of the ordered tiled GEMM machine (#252): the register tiles of
    a block's threads partition its [BM x BN] staged tile, and the published
    outputs of the grid partition the active output rectangle. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Arith.Arith Lia.
From Kcert.Spec.machine Require Import OrderedTileGemm.
Import ListNotations.
Open Scope nat_scope.

(** The arithmetic facts [gt_validb] establishes. *)
Record gt_geometry s t : Prop := {
  gg_lm:0<gt_lm t;
  gg_lanes:gt_lm t*gt_ln t=32;
  gg_wm:gt_wm t=gt_tm t*gt_lm t;
  gg_wn:gt_wn t=gt_tn t*gt_ln t;
  gg_tm:gt_tm t=4*(gt_tm t/4);
  gg_tn:gt_tn t=4*(gt_tn t/4);
  gg_tm0:0<gt_tm t;
  gg_tn0:0<gt_tn t;
  gg_bm:gt_bm t=gt_warps_m t*gt_wm t;
  gg_bn:gt_bn t=gt_warps_n t*gt_wn t;
  gg_bm0:0<gt_bm t;
  gg_bn0:0<gt_bn t;
  gg_bk:0<gt_bk t;
  gg_rows:gt_bm t<=gt_rows_cap s;
  gg_columns:gt_bn t<=gt_columns s;
  gg_batch:gt_batch_validb s t=true
}.

Lemma gt_divides : forall a b,0<b -> a mod b=0 -> a=a/b*b.
Proof. intros a b B M;pose proof (Nat.div_mod_eq a b);lia. Qed.

Theorem gt_validb_geometry : forall s t,gt_validb s t=true -> gt_geometry s t.
Proof.
  intros s t Valid;unfold gt_validb in Valid;repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[[[[[[[[[[[[[[[[Lm Lanes] Wm0] Wn0] WmL] WnL] Tm0] Tm4] Tn0] Tn4] Bm0] BmW] Bn0] BnW] Bk0] Rows] Columns] Batch].
  apply Nat.ltb_lt in Lm,Wm0,Wn0,Tm0,Tn0,Bm0,Bn0,Bk0;apply Nat.eqb_eq in Lanes,WmL,WnL,Tm4,Tn4,BmW,BnW;
    apply Nat.leb_le in Rows,Columns.
  assert (Ln0:0<gt_ln t).
  { unfold gt_ln;pose proof (gt_divides 32 (gt_lm t) Lm Lanes);destruct (32/gt_lm t);lia. }
  constructor;try assumption.
  - unfold gt_ln;pose proof (gt_divides 32 (gt_lm t) Lm Lanes);lia.
  - unfold gt_tm;exact (gt_divides _ _ Lm WmL).
  - unfold gt_tn;exact (gt_divides _ _ Ln0 WnL).
  - pose proof (gt_divides _ 4 ltac:(lia) Tm4);lia.
  - pose proof (gt_divides _ 4 ltac:(lia) Tn4);lia.
  - unfold gt_warps_m;exact (gt_divides _ _ Wm0 BmW).
  - unfold gt_warps_n;exact (gt_divides _ _ Wn0 BnW).
Qed.

(** Unique positional representation. *)
Lemma gt_radix : forall x a b,b<x -> (a*x+b)/x=a /\ (a*x+b) mod x=b.
Proof.
  intros x a b B;split.
  - symmetry;apply (Nat.div_unique _ _ _ b);[exact B|ring].
  - symmetry;apply (Nat.mod_unique _ _ a);[exact B|ring].
Qed.
Lemma gt_rep : forall x a b a' b',b<x -> b'<x -> a*x+b=a'*x+b' -> a=a' /\ b=b'.
Proof.
  intros x a b a' b' B B' Same.
  destruct (gt_radix x a b B) as [D M];destruct (gt_radix x a' b' B') as [D' M'].
  rewrite Same in D,M;split;congruence.
Qed.
Lemma gt_mixed : forall a b x y,a<x -> b<y -> a*y+b<x*y.
Proof. intros a b x y A B;assert ((a+1)*y<=x*y) by (apply Nat.mul_le_mono_r;lia);lia. Qed.
Lemma gt_split : forall a x,0<x -> a=a/x*x+a mod x /\ a mod x<x.
Proof. intros a x X;pose proof (Nat.div_mod_eq a x);pose proof (Nat.mod_upper_bound a x ltac:(lia));lia. Qed.

Lemma gt_batch_div : forall bm m q rho,0<bm -> 0<m -> m mod bm=0 -> rho<bm -> (q*bm+rho)/m=(q*bm)/m.
Proof.
  intros bm m q rho Bm M Divides Rho.
  pose proof (Nat.div_mod_eq m bm) as Dm;rewrite Divides,Nat.add_0_r in Dm.
  set (u:=m/bm) in *;clearbody u.
  assert (U:0<u) by (destruct u;lia).
  pose proof (Nat.div_mod_eq q u) as Dq;pose proof (Nat.mod_upper_bound q u ltac:(lia)) as Mq.
  assert (Low:q*bm=(q/u)*m+(q mod u)*bm) by (rewrite Dm;rewrite Dq at 1;ring).
  assert (Top:(q mod u+1)*bm<=u*bm) by (apply Nat.mul_le_mono_r;lia).
  rewrite Low,<-Nat.add_assoc.
  assert (E1:(q/u*m+(q mod u*bm+rho))/m=q/u) by (symmetry;apply (Nat.div_unique _ _ _ (q mod u*bm+rho));[lia|ring]).
  assert (E2:(q/u*m+q mod u*bm)/m=q/u) by (symmetry;apply (Nat.div_unique _ _ _ (q mod u*bm));[lia|ring]).
  rewrite E1,E2;reflexivity.
Qed.

Section Geometry.
Variable s:gt_shape.
Variable t:gt_tile.
Hypothesis G:gt_geometry s t.
Let tq:=gt_tm t/4.
Let nq:=gt_tn t/4.

Lemma gt_ln_positive : 0<gt_ln t.
Proof. pose proof (gg_lanes _ _ G);destruct (gt_ln t);lia. Qed.
Lemma gt_warps_m_positive : 0<gt_warps_m t.
Proof. pose proof (gg_bm _ _ G);pose proof (gg_bm0 _ _ G);destruct (gt_warps_m t);lia. Qed.
Lemma gt_warps_n_positive : 0<gt_warps_n t.
Proof. pose proof (gg_bn _ _ G);pose proof (gg_bn0 _ _ G);destruct (gt_warps_n t);lia. Qed.

(** Local rows in positional form. *)
Lemma gt_local_row_form : forall tid i,
  gt_local_row t tid i=(((tid/32/gt_warps_n t)*tq+i/4)*gt_lm t+tid mod 32/gt_ln t)*4+i mod 4.
Proof.
  intros tid i;unfold gt_local_row;rewrite (gg_wm _ _ G).
  replace (gt_tm t) with (4*tq) by (unfold tq;symmetry;exact (gg_tm _ _ G));ring.
Qed.
Lemma gt_local_col_form : forall tid j,
  gt_local_col t tid j=(((tid/32 mod gt_warps_n t)*nq+j/4)*gt_ln t+tid mod 32 mod gt_ln t)*4+j mod 4.
Proof.
  intros tid j;unfold gt_local_col;rewrite (gg_wn _ _ G).
  replace (gt_tn t) with (4*nq) by (unfold nq;symmetry;exact (gg_tn _ _ G));ring.
Qed.

Lemma gt_local_row_bound : forall tid i,tid<gt_threads t -> i<gt_tm t -> gt_local_row t tid i<gt_bm t.
Proof.
  intros tid i Tid I;rewrite gt_local_row_form,(gg_bm _ _ G),(gg_wm _ _ G).
  pose proof (gg_tm _ _ G) as Tm;fold tq in Tm;pose proof (gg_lm _ _ G);pose proof gt_ln_positive;pose proof (gg_lanes _ _ G).
  pose proof gt_warps_n_positive.
  unfold gt_threads in Tid.
  assert (W:tid/32/gt_warps_n t<gt_warps_m t).
  { apply Nat.Div0.div_lt_upper_bound;apply Nat.Div0.div_lt_upper_bound;lia. }
  assert (Q:i/4<tq) by (apply Nat.Div0.div_lt_upper_bound;lia).
  assert (L:tid mod 32/gt_ln t<gt_lm t).
  { apply Nat.Div0.div_lt_upper_bound;pose proof (Nat.mod_upper_bound tid 32 ltac:(lia));lia. }
  pose proof (Nat.mod_upper_bound i 4 ltac:(lia)).
  rewrite Tm.
  pose proof (gt_mixed _ _ _ _ W Q) as A1;pose proof (gt_mixed _ _ _ _ A1 L) as A2.
  pose proof (gt_mixed _ _ _ _ A2 (Nat.mod_upper_bound i 4 ltac:(lia))) as A3.
  replace (gt_warps_m t*(4*tq*gt_lm t)) with (gt_warps_m t*tq*gt_lm t*4) by ring;exact A3.
Qed.
Lemma gt_local_col_bound : forall tid j,tid<gt_threads t -> j<gt_tn t -> gt_local_col t tid j<gt_bn t.
Proof.
  intros tid j Tid J;rewrite gt_local_col_form,(gg_bn _ _ G),(gg_wn _ _ G).
  pose proof (gg_tn _ _ G) as Tn;fold nq in Tn;pose proof (gg_lm _ _ G);pose proof gt_ln_positive;pose proof (gg_lanes _ _ G).
  pose proof gt_warps_n_positive.
  assert (W:tid/32 mod gt_warps_n t<gt_warps_n t) by (apply Nat.mod_upper_bound;lia).
  assert (Q:j/4<nq) by (apply Nat.Div0.div_lt_upper_bound;lia).
  assert (L:tid mod 32 mod gt_ln t<gt_ln t) by (apply Nat.mod_upper_bound;lia).
  pose proof (Nat.mod_upper_bound j 4 ltac:(lia)).
  rewrite Tn.
  pose proof (gt_mixed _ _ _ _ W Q) as A1;pose proof (gt_mixed _ _ _ _ A1 L) as A2.
  pose proof (gt_mixed _ _ _ _ A2 (Nat.mod_upper_bound j 4 ltac:(lia))) as A3.
  replace (gt_warps_n t*(4*nq*gt_ln t)) with (gt_warps_n t*nq*gt_ln t*4) by ring;exact A3.
Qed.

(** Distinct register positions of a block hold distinct local outputs. *)
Theorem gt_local_injective : forall tid tid' i i' j j',
  tid<gt_threads t -> tid'<gt_threads t -> i<gt_tm t -> i'<gt_tm t -> j<gt_tn t -> j'<gt_tn t ->
  gt_local_row t tid i=gt_local_row t tid' i' -> gt_local_col t tid j=gt_local_col t tid' j' ->
  tid=tid' /\ i=i' /\ j=j'.
Proof.
  intros tid tid' i i' j j' T T' I I' J J' Row Col.
  rewrite !gt_local_row_form in Row;rewrite !gt_local_col_form in Col.
  pose proof (gg_tm _ _ G) as Tm;fold tq in Tm;pose proof (gg_tn _ _ G) as Tn;fold nq in Tn.
  pose proof (gg_lm _ _ G);pose proof gt_ln_positive;pose proof (gg_lanes _ _ G);pose proof gt_warps_n_positive.
  assert (Lm:forall x,x<gt_threads t -> x mod 32/gt_ln t<gt_lm t).
  { intros x _;apply Nat.Div0.div_lt_upper_bound;pose proof (Nat.mod_upper_bound x 32 ltac:(lia));lia. }
  assert (Ln:forall x,x mod 32 mod gt_ln t<gt_ln t) by (intros;apply Nat.mod_upper_bound;lia).
  assert (Qm:forall x,x<gt_tm t -> x/4<tq) by (intros;apply Nat.Div0.div_lt_upper_bound;lia).
  assert (Qn:forall x,x<gt_tn t -> x/4<nq) by (intros;apply Nat.Div0.div_lt_upper_bound;lia).
  destruct (gt_rep 4 _ _ _ _ (Nat.mod_upper_bound i 4 ltac:(lia)) (Nat.mod_upper_bound i' 4 ltac:(lia)) Row) as [R1 Ei].
  destruct (gt_rep _ _ _ _ _ (Lm _ T) (Lm _ T') R1) as [R2 Li].
  destruct (gt_rep _ _ _ _ _ (Qm _ I) (Qm _ I') R2) as [Wq Gi].
  destruct (gt_rep 4 _ _ _ _ (Nat.mod_upper_bound j 4 ltac:(lia)) (Nat.mod_upper_bound j' 4 ltac:(lia)) Col) as [C1 Ej].
  destruct (gt_rep _ _ _ _ _ (Ln tid) (Ln tid') C1) as [C2 Lj].
  destruct (gt_rep _ _ _ _ _ (Qn _ J) (Qn _ J') C2) as [Wr Gj].
  pose proof (Nat.div_mod_eq i 4);pose proof (Nat.div_mod_eq i' 4);pose proof (Nat.div_mod_eq j 4);pose proof (Nat.div_mod_eq j' 4).
  pose proof (Nat.div_mod_eq (tid/32) (gt_warps_n t));pose proof (Nat.div_mod_eq (tid'/32) (gt_warps_n t)).
  pose proof (Nat.div_mod_eq (tid mod 32) (gt_ln t));pose proof (Nat.div_mod_eq (tid' mod 32) (gt_ln t)).
  pose proof (Nat.div_mod_eq tid 32);pose proof (Nat.div_mod_eq tid' 32).
  split;[|split;lia].
  assert (tid/32=tid'/32) by lia.
  assert (tid mod 32=tid' mod 32) by lia.
  lia.
Qed.

(** Every local output of a block is some thread's register position. *)
Theorem gt_local_cover : forall rho gam,rho<gt_bm t -> gam<gt_bn t ->
  exists tid i j,tid<gt_threads t /\ i<gt_tm t /\ j<gt_tn t /\ gt_local_row t tid i=rho /\ gt_local_col t tid j=gam.
Proof.
  intros rho gam Rho Gam.
  pose proof (gg_tm _ _ G) as Tm;fold tq in Tm;pose proof (gg_tn _ _ G) as Tn;fold nq in Tn.
  pose proof (gg_lm _ _ G);pose proof gt_ln_positive;pose proof (gg_lanes _ _ G);pose proof gt_warps_n_positive.
  pose proof gt_warps_m_positive.
  assert (Tq:0<tq) by (pose proof (gg_tm0 _ _ G);lia).
  assert (Nq:0<nq) by (pose proof (gg_tn0 _ _ G);lia).
  rewrite (gg_bm _ _ G),(gg_wm _ _ G),Tm in Rho;rewrite (gg_bn _ _ G),(gg_wn _ _ G),Tn in Gam.
  (* rows *)
  destruct (gt_split rho 4 ltac:(lia)) as [R0 E].
  destruct (gt_split (rho/4) (gt_lm t) ltac:(lia)) as [R1 L].
  destruct (gt_split (rho/4/gt_lm t) tq Tq) as [R2 Q].
  set (e:=rho mod 4) in *;set (l:=rho/4 mod gt_lm t) in *;set (g:=rho/4/gt_lm t mod tq) in *;set (wq:=rho/4/gt_lm t/tq) in *.
  assert (Wq:wq<gt_warps_m t).
  { unfold wq;apply Nat.Div0.div_lt_upper_bound;apply Nat.Div0.div_lt_upper_bound;apply Nat.Div0.div_lt_upper_bound;nia. }
  (* columns *)
  destruct (gt_split gam 4 ltac:(lia)) as [C0 E'].
  destruct (gt_split (gam/4) (gt_ln t) ltac:(lia)) as [C1 L'].
  destruct (gt_split (gam/4/gt_ln t) nq Nq) as [C2 Q'].
  set (e':=gam mod 4) in *;set (l':=gam/4 mod gt_ln t) in *;set (g':=gam/4/gt_ln t mod nq) in *;set (wr:=gam/4/gt_ln t/nq) in *.
  assert (Wr:wr<gt_warps_n t).
  { unfold wr;apply Nat.Div0.div_lt_upper_bound;apply Nat.Div0.div_lt_upper_bound;apply Nat.Div0.div_lt_upper_bound;nia. }
  set (warp:=wq*gt_warps_n t+wr);set (lane:=l*gt_ln t+l').
  assert (Lane:lane<32) by (unfold lane;nia).
  assert (Warp:warp<gt_warps_m t*gt_warps_n t) by (unfold warp;nia).
  exists (warp*32+lane),(g*4+e),(g'*4+e').
  destruct (gt_radix 32 warp lane Lane) as [Dw Ml].
  destruct (gt_radix (gt_warps_n t) wq wr Wr) as [Dq Mr].
  destruct (gt_radix (gt_ln t) l l' L') as [Dl Ml'].
  destruct (gt_radix 4 g e E) as [Dg Me].
  destruct (gt_radix 4 g' e' E') as [Dg' Me'].
  split;[unfold gt_threads;nia|].
  split;[nia|split;[nia|]].
  rewrite gt_local_row_form,gt_local_col_form,Dw,Ml.
  unfold warp at 1;rewrite Dq;unfold warp;rewrite Mr;unfold lane;rewrite Dl,Ml',Dg,Me,Dg',Me'.
  split;nia.
Qed.

(** ** Tiles *)
Lemma gt_tiles_n_positive : 0<gt_tiles_n s t.
Proof.
  unfold gt_tiles_n;pose proof (gg_bn0 _ _ G);pose proof (gg_columns _ _ G).
  apply Nat.div_str_pos;lia.
Qed.

(** Per-batch tile rows ([gt_batch_shift]): the capacity is whole batches of at least [BM] rows, a batch has
    [TPB >= 1] tile rows, a local tile row starts inside its batch, and a local row lies in a local tile row. *)
Lemma gt_shift_facts : gt_batch_shift (gt_operands s)=true ->
  0<gt_batch_rows (gt_operands s) /\ gt_bm t<=gt_batch_rows (gt_operands s) /\
  gt_rows_cap s=gt_rows_cap s/gt_batch_rows (gt_operands s)*gt_batch_rows (gt_operands s) /\
  0<gt_batch_tiles s t /\
  (forall l,l<gt_batch_tiles s t -> l*gt_bm t+gt_bm t<=gt_batch_rows (gt_operands s)+gt_bm t-1) /\
  (forall i,i<gt_batch_rows (gt_operands s) -> i/gt_bm t<gt_batch_tiles s t).
Proof.
  intros Shift;pose proof (gg_batch _ _ G) as Batch;pose proof (gg_bm0 _ _ G) as Bm0;unfold gt_batch_validb in Batch.
  rewrite Shift in Batch.
  destruct (gt_batch_rows (gt_operands s)) as [|rb] eqn:Rb;[discriminate|].
  apply Bool.andb_true_iff in Batch as [Le Cap];apply Nat.leb_le in Le;apply Nat.eqb_eq in Cap.
  unfold gt_batch_tiles;rewrite Rb.
  set (bm:=gt_bm t) in *.
  pose proof (Nat.div_mod_eq (S rb+bm-1) bm) as D;pose proof (Nat.mod_upper_bound (S rb+bm-1) bm ltac:(lia)) as M.
  split;[lia|split;[exact Le|split;[pose proof (gt_divides (gt_rows_cap s) (S rb) ltac:(lia) Cap);lia|split]]].
  - apply Nat.div_str_pos;lia.
  - split.
    + intros l L.
      assert (l*bm+bm<=(S rb+bm-1)/bm*bm) by (replace (l*bm+bm) with ((l+1)*bm) by ring;apply Nat.mul_le_mono_r;lia).
      lia.
    + intros i I.
      (* i < S rb <= bm * ((S rb + bm - 1) / bm) *)
      apply Nat.Div0.div_lt_upper_bound;lia.
Qed.

Lemma gt_row_window : forall tile,gt_row_base s t tile<=gt_row0 s t tile /\ gt_row_base s t tile+gt_bm t<=gt_rows_cap s.
Proof.
  intros tile;pose proof (gg_rows _ _ G);unfold gt_row_base,gt_row0.
  destruct (gt_batch_shift (gt_operands s)) eqn:Shift.
  - split.
    + pose proof (Nat.le_min_l (gt_tile_row s t tile/gt_batch_tiles s t*gt_batch_rows (gt_operands s)+
        Nat.min (gt_tile_row s t tile mod gt_batch_tiles s t*gt_bm t) (gt_batch_rows (gt_operands s)-gt_bm t))
        (gt_rows_cap s-gt_bm t)).
      pose proof (Nat.le_min_l (gt_tile_row s t tile mod gt_batch_tiles s t*gt_bm t) (gt_batch_rows (gt_operands s)-gt_bm t)).
      lia.
    + pose proof (Nat.le_min_r (gt_tile_row s t tile/gt_batch_tiles s t*gt_batch_rows (gt_operands s)+
        Nat.min (gt_tile_row s t tile mod gt_batch_tiles s t*gt_bm t) (gt_batch_rows (gt_operands s)-gt_bm t))
        (gt_rows_cap s-gt_bm t));lia.
  - split;[apply Nat.le_min_l|].
    pose proof (Nat.le_min_r (gt_tile_row s t tile*gt_bm t) (gt_rows_cap s-gt_bm t));lia.
Qed.
Lemma gt_col_window : forall tile,gt_col_base s t tile<=gt_col0 s t tile /\ gt_col_base s t tile+gt_bn t<=gt_columns s.
Proof.
  intros tile;unfold gt_col_base;pose proof (gg_columns _ _ G);split;[apply Nat.le_min_l|].
  pose proof (Nat.le_min_r (gt_col0 s t tile) (gt_columns s-gt_bn t));lia.
Qed.

(** The tile row of an output row: [r / BM], or with per-batch tile rows local tile row [(r mod RB) / BM] of
    batch [r / RB]. *)
Definition gt_row_tile r :=
  if gt_batch_shift (gt_operands s)
  then r/gt_batch_rows (gt_operands s)*gt_batch_tiles s t+r mod gt_batch_rows (gt_operands s)/gt_bm t
  else r/gt_bm t.
(** The block of an output row and column. *)
Definition gt_output_tile r c := gt_row_tile r*gt_tiles_n s t+c/gt_bn t.

Lemma gt_col_tile_bound : forall c,c<gt_columns s -> c/gt_bn t<gt_tiles_n s t.
Proof.
  intros c C;unfold gt_tiles_n;pose proof (gg_bn0 _ _ G).
  apply Nat.Div0.div_lt_upper_bound.
  pose proof (Nat.div_mod_eq (gt_columns s+gt_bn t-1) (gt_bn t)) as D.
  pose proof (Nat.mod_upper_bound (gt_columns s+gt_bn t-1) (gt_bn t) ltac:(lia)).
  pose proof (Nat.mul_div_le c (gt_bn t));nia.
Qed.
Lemma gt_output_tile_parts : forall r c,c<gt_columns s ->
  gt_tile_row s t (gt_output_tile r c)=gt_row_tile r /\ gt_tile_col s t (gt_output_tile r c)=c/gt_bn t.
Proof.
  intros r c C;unfold gt_tile_row,gt_tile_col,gt_output_tile.
  exact (gt_radix _ _ _ (gt_col_tile_bound c C)).
Qed.
Lemma gt_row_tile_bound : forall r,r<gt_rows_cap s -> gt_row_tile r<gt_tiles_m s t.
Proof.
  intros r R;unfold gt_row_tile,gt_tiles_m;pose proof (gg_bm0 _ _ G).
  destruct (gt_batch_shift (gt_operands s)) eqn:Shift.
  - destruct (gt_shift_facts Shift) as (Rb0&_&Cap&_&_&Local).
    assert (Q:r/gt_batch_rows (gt_operands s)<gt_rows_cap s/gt_batch_rows (gt_operands s)).
    { apply Nat.Div0.div_lt_upper_bound;lia. }
    apply gt_mixed;[exact Q|apply Local,Nat.mod_upper_bound;lia].
  - pose proof (Nat.div_mod_eq (gt_rows_cap s+gt_bm t-1) (gt_bm t)) as D.
    pose proof (Nat.mod_upper_bound (gt_rows_cap s+gt_bm t-1) (gt_bm t) ltac:(lia)).
    apply Nat.Div0.div_lt_upper_bound;lia.
Qed.
Lemma gt_output_tile_grid : forall r c,r<gt_rows_cap s -> c<gt_columns s -> gt_output_tile r c<gt_grid s t.
Proof.
  intros r c R C;unfold gt_output_tile,gt_grid.
  exact (gt_mixed _ _ _ _ (gt_row_tile_bound r R) (gt_col_tile_bound c C)).
Qed.

(** The staged window of a tile row in per-batch form: below the capacity it starts inside batch [tr / TPB]. *)
Lemma gt_shift_window : forall tile,gt_batch_shift (gt_operands s)=true ->
  gt_row0 s t tile<gt_rows_cap s ->
  gt_row0 s t tile=gt_tile_row s t tile/gt_batch_tiles s t*gt_batch_rows (gt_operands s)+
    gt_tile_row s t tile mod gt_batch_tiles s t*gt_bm t /\
  gt_row_base s t tile=gt_tile_row s t tile/gt_batch_tiles s t*gt_batch_rows (gt_operands s)+
    Nat.min (gt_tile_row s t tile mod gt_batch_tiles s t*gt_bm t) (gt_batch_rows (gt_operands s)-gt_bm t) /\
  gt_tile_row s t tile/gt_batch_tiles s t*gt_batch_rows (gt_operands s)+gt_batch_rows (gt_operands s)<=gt_rows_cap s.
Proof.
  intros tile Shift Below;destruct (gt_shift_facts Shift) as (Rb0&Le&Cap&Tpb0&Start&_).
  unfold gt_row0 in Below|-*;unfold gt_row_base;rewrite Shift in *.
  set (q:=gt_tile_row s t tile/gt_batch_tiles s t) in *;set (l:=gt_tile_row s t tile mod gt_batch_tiles s t) in *.
  set (rb:=gt_batch_rows (gt_operands s)) in *;set (bm:=gt_bm t) in *;set (cap:=gt_rows_cap s) in *.
  assert (Q:q<cap/rb).
  { destruct (Nat.lt_ge_cases q (cap/rb)) as [H|H];[exact H|].
    assert (cap/rb*rb<=q*rb) by (apply Nat.mul_le_mono_r;exact H);lia. }
  assert (Top:q*rb+rb<=cap) by (replace (q*rb+rb) with ((q+1)*rb) by ring;rewrite Cap;apply Nat.mul_le_mono_r;lia).
  split;[reflexivity|split;[|exact Top]].
  pose proof (Nat.le_min_r (l*bm) (rb-bm));apply Nat.min_l;lia.
Qed.

(** An output an active block owns lies in that block's window. *)
Lemma gt_owned_tile : forall tile r c,
  gt_row0 s t tile<=r -> r<gt_row_base s t tile+gt_bm t ->
  gt_col0 s t tile<=c -> c<gt_col_base s t tile+gt_bn t ->
  gt_row_tile r=gt_tile_row s t tile /\ c/gt_bn t=gt_tile_col s t tile.
Proof.
  intros tile r c R0 R1 C0 C1;pose proof (gt_row_window tile);pose proof (gt_col_window tile).
  pose proof (gg_bm0 _ _ G);pose proof (gg_bn0 _ _ G).
  split;[|symmetry;unfold gt_col0 in *;apply (Nat.div_unique _ _ _ (c-gt_tile_col s t tile*gt_bn t));lia].
  unfold gt_row_tile;destruct (gt_batch_shift (gt_operands s)) eqn:Shift.
  - destruct (gt_shift_facts Shift) as (Rb0&Le&Cap&Tpb0&Start&Local).
    assert (Below:gt_row0 s t tile<gt_rows_cap s) by lia.
    destruct (gt_shift_window tile Shift Below) as (Row0&Base&Top).
    set (q:=gt_tile_row s t tile/gt_batch_tiles s t) in *;set (l:=gt_tile_row s t tile mod gt_batch_tiles s t) in *.
    set (rb:=gt_batch_rows (gt_operands s)) in *;set (bm:=gt_bm t) in *.
    assert (L:l<gt_batch_tiles s t) by (apply Nat.mod_upper_bound;lia).
    pose proof (Start l L) as SL.
    pose proof (Nat.le_min_l (l*bm) (rb-bm)) as M1;pose proof (Nat.le_min_r (l*bm) (rb-bm)) as M2.
    assert (Rq:r/rb=q) by (symmetry;apply (Nat.div_unique _ _ _ (r-q*rb));lia).
    assert (Rm:r mod rb=r-q*rb) by (symmetry;apply (Nat.mod_unique _ _ q);lia).
    assert (Rl:(r-q*rb)/bm=l) by (symmetry;apply (Nat.div_unique _ _ _ (r-q*rb-l*bm));lia).
    rewrite Rq,Rm,Rl;unfold q,l;pose proof (Nat.div_mod_eq (gt_tile_row s t tile) (gt_batch_tiles s t));lia.
  - unfold gt_row0 in *;rewrite Shift in *.
    symmetry;apply (Nat.div_unique _ _ _ (r-gt_tile_row s t tile*gt_bm t));lia.
Qed.

(** Conversely, the block of an output owns it: the output lies in its window. *)
Lemma gt_output_tile_window : forall r c,r<gt_rows_cap s -> c<gt_columns s ->
  gt_row0 s t (gt_output_tile r c)<=r /\ r<gt_row_base s t (gt_output_tile r c)+gt_bm t /\
  gt_col0 s t (gt_output_tile r c)<=c /\ c<gt_col_base s t (gt_output_tile r c)+gt_bn t /\
  r<gt_row0 s t (gt_output_tile r c)+gt_bm t /\ c<gt_col0 s t (gt_output_tile r c)+gt_bn t.
Proof.
  intros r c R C;destruct (gt_output_tile_parts r c C) as [Tr Tc].
  pose proof (gg_bm0 _ _ G);pose proof (gg_bn0 _ _ G);pose proof (gg_rows _ _ G);pose proof (gg_columns _ _ G).
  assert (Cols:gt_col0 s t (gt_output_tile r c)<=c /\ c<gt_col_base s t (gt_output_tile r c)+gt_bn t /\
    c<gt_col0 s t (gt_output_tile r c)+gt_bn t).
  { unfold gt_col_base,gt_col0;rewrite Tc.
    pose proof (Nat.div_mod_eq c (gt_bn t));pose proof (Nat.mod_upper_bound c (gt_bn t) ltac:(lia)).
    split;[lia|split;[|lia]].
    destruct (Nat.le_gt_cases (c/gt_bn t*gt_bn t) (gt_columns s-gt_bn t)) as [Le|Gt];
      [rewrite Nat.min_l by exact Le;lia|rewrite Nat.min_r by lia;lia]. }
  unfold gt_row_tile in Tr;destruct (gt_batch_shift (gt_operands s)) eqn:Shift.
  - destruct (gt_shift_facts Shift) as (Rb0&Le&Cap&Tpb0&Start&Local).
    set (rb:=gt_batch_rows (gt_operands s)) in *;set (bm:=gt_bm t) in *;set (tpb:=gt_batch_tiles s t) in *.
    assert (Lb:r mod rb/bm<tpb) by (apply Local,Nat.mod_upper_bound;lia).
    destruct (gt_radix tpb (r/rb) (r mod rb/bm) Lb) as [Dq Dl].
    assert (Row0:gt_row0 s t (gt_output_tile r c)=r/rb*rb+r mod rb/bm*bm).
    { unfold gt_row0;rewrite Shift,Tr;fold rb tpb bm;rewrite Dq,Dl;reflexivity. }
    pose proof (Nat.div_mod_eq r rb);pose proof (Nat.mod_upper_bound r rb ltac:(lia)).
    pose proof (Nat.div_mod_eq (r mod rb) bm);pose proof (Nat.mod_upper_bound (r mod rb) bm ltac:(lia)).
    assert (Below:gt_row0 s t (gt_output_tile r c)<gt_rows_cap s) by lia.
    destruct (gt_shift_window _ Shift Below) as (_&Base&Top).
    rewrite Tr in Base;fold rb tpb bm in Base;rewrite Dq,Dl in Base.
    pose proof (Nat.le_min_l (r mod rb/bm*bm) (rb-bm));pose proof (Nat.le_min_r (r mod rb/bm*bm) (rb-bm)).
    split;[lia|split;[|split;[tauto|split;[tauto|split;[lia|tauto]]]]].
    rewrite Base;destruct (Nat.le_gt_cases (r mod rb/bm*bm) (rb-bm)) as [L|L];
      [rewrite Nat.min_l by exact L;lia|rewrite Nat.min_r by lia;lia].
  - assert (Rows:gt_row0 s t (gt_output_tile r c)<=r /\ r<gt_row_base s t (gt_output_tile r c)+gt_bm t /\
      r<gt_row0 s t (gt_output_tile r c)+gt_bm t).
    { unfold gt_row_base,gt_row0;rewrite Shift,Tr.
      pose proof (Nat.div_mod_eq r (gt_bm t));pose proof (Nat.mod_upper_bound r (gt_bm t) ltac:(lia)).
      split;[lia|split;[|lia]].
      destruct (Nat.le_gt_cases (r/gt_bm t*gt_bm t) (gt_rows_cap s-gt_bm t)) as [Le|Gt];
        [rewrite Nat.min_l by exact Le;lia|rewrite Nat.min_r by lia;lia]. }
    tauto.
Qed.

(** A batched tile's staged rows share the batch of its staged origin (#411). *)
Lemma gt_row_base_batch : forall tile rho k c,rho<gt_bm t ->
  gt_b_index s (gt_row_base s t tile+rho) k c=gt_b_index s (gt_row_base s t tile) k c.
Proof.
  intros tile rho k c Rho;unfold gt_b_index.
  pose proof (gg_bm0 _ _ G) as Bm0;pose proof (gg_rows _ _ G) as Rows.
  destruct (gt_batch_shift (gt_operands s)) eqn:Shift.
  - destruct (gt_shift_facts Shift) as (Rb0&Le&Cap&Tpb0&Start&Local).
    destruct (gt_batch_rows (gt_operands s)) as [|rb] eqn:Rb;[lia|].
    (* the staged rows lie in one batch: [base, base + BM) inside [q*RB, q*RB + RB) *)
    assert (Same:(gt_row_base s t tile+rho)/S rb=gt_row_base s t tile/S rb).
    { pose proof (gt_row_window tile) as [_ W].
      unfold gt_row_base in *;rewrite Shift in *;rewrite Rb in *.
      set (q:=gt_tile_row s t tile/gt_batch_tiles s t) in *;set (l:=gt_tile_row s t tile mod gt_batch_tiles s t) in *.
      set (bm:=gt_bm t) in *;set (cap:=gt_rows_cap s) in *.
      pose proof (Nat.le_min_l (l*bm) (S rb-bm));pose proof (Nat.le_min_r (l*bm) (S rb-bm)).
      destruct (Nat.le_gt_cases (q*S rb+Nat.min (l*bm) (S rb-bm)) (cap-bm)) as [In|Out].
      - rewrite Nat.min_l in * by exact In.
        assert (D1:(q*S rb+Nat.min (l*bm) (S rb-bm)+rho)/S rb=q)
          by (symmetry;apply (Nat.div_unique _ _ _ (Nat.min (l*bm) (S rb-bm)+rho));lia).
        assert (D2:(q*S rb+Nat.min (l*bm) (S rb-bm))/S rb=q)
          by (symmetry;apply (Nat.div_unique _ _ _ (Nat.min (l*bm) (S rb-bm)));lia).
        rewrite D1,D2;reflexivity.
      - rewrite Nat.min_r in * by lia.
        (* the last [BM] rows of the capacity lie in its last batch *)
        set (u:=cap/S rb) in *.
        assert (U:0<u) by (destruct u;lia).
        assert (D1:(cap-bm+rho)/S rb=u-1) by (symmetry;apply (Nat.div_unique _ _ _ (cap-bm+rho-(u-1)*S rb));nia).
        assert (D2:(cap-bm)/S rb=u-1) by (symmetry;apply (Nat.div_unique _ _ _ (cap-bm-(u-1)*S rb));nia).
        rewrite D1,D2;reflexivity. }
    rewrite Same;reflexivity.
  - pose proof (gg_batch _ _ G) as Batch;unfold gt_batch_validb in Batch;rewrite Shift in Batch.
    destruct (gt_batch_rows (gt_operands s)) as [|rb] eqn:Rb;[reflexivity|].
    apply Bool.andb_true_iff in Batch as [Divides Cap];apply Nat.eqb_eq in Divides,Cap.
    (* the staged origin is a multiple of BM *)
    assert (Base:exists q,gt_row_base s t tile=q*gt_bm t).
    { unfold gt_row_base,gt_row0;rewrite Shift.
      destruct (Nat.le_gt_cases (gt_tile_row s t tile*gt_bm t) (gt_rows_cap s-gt_bm t)) as [Le|Gt].
      - rewrite Nat.min_l by exact Le;exists (gt_tile_row s t tile);reflexivity.
      - rewrite Nat.min_r by lia;exists (gt_rows_cap s/gt_bm t-1).
        pose proof (gt_divides _ _ Bm0 Cap);rewrite Nat.mul_sub_distr_r;lia. }
    destruct Base as [q ->].
    rewrite (gt_batch_div _ (S rb) q rho Bm0 ltac:(lia) Divides Rho);reflexivity.
Qed.
Lemma gt_tile_parts_unique : forall tile tile',tile<gt_grid s t -> tile'<gt_grid s t ->
  gt_tile_row s t tile=gt_tile_row s t tile' -> gt_tile_col s t tile=gt_tile_col s t tile' -> tile=tile'.
Proof.
  intros tile tile' _ _ R C;unfold gt_tile_row,gt_tile_col in *.
  pose proof (Nat.div_mod_eq tile (gt_tiles_n s t));pose proof (Nat.div_mod_eq tile' (gt_tiles_n s t));lia.
Qed.
End Geometry.

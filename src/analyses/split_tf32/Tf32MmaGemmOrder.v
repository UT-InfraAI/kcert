(** The group-M tile order of the single-pass TF32 GEMM machine (spec/machine/Tf32MmaGemm.v) is a bijection
    of the scheduled tiles: [tm_order_tile] and [tm_order_slot] are inverse on [0, sg_tiles), for the group of
    any shape ([tm_group_of]: [tm_group], or at most one K slice's tile rows, #1340). *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import OrderedTileGemm SplitTf32Gemm Tf32MmaGemm.
Open Scope nat_scope.

Section OrderIn.
Variables G tr tn:nat.
Hypothesis G0:0<G.
Hypothesis Tn:0<tn.

Lemma tm_order_tile_slot_in_raw : forall slot,slot<tr*tn ->
  tm_order_tile_in G tr tn slot<tr*tn /\ tm_order_slot_in G tr tn (tm_order_tile_in G tr tn slot)=slot.
Proof.
  intros slot Slot.
  unfold tm_order_tile_in,tm_order_slot_in;cbv zeta.
  set (span:=G*tn).
  assert (Sp:0<span) by (unfold span;nia).
  pose proof (Nat.div_mod slot span ltac:(lia)) as Ds;pose proof (Nat.mod_upper_bound slot span ltac:(lia)) as Bs.
  set (q:=slot/span) in *;set (g:=slot mod span) in *.
  set (first:=q*G).
  assert (First:first<tr).
  { unfold first,span in *;destruct (Nat.lt_ge_cases (q*G) tr) as [L|L];[exact L|].
    assert (q*G*tn<=slot) by (rewrite Ds;nia);nia. }
  set (size:=Nat.min (tr-first) G).
  assert (Size0:0<size) by (unfold size;lia).
  assert (Gs:g<size*tn).
  { unfold size;destruct (Nat.min_spec (tr-first) G) as [[L E]|[L E]];rewrite E.
    - unfold first,span in *;nia.
    - unfold span in Bs;nia. }
  pose proof (Nat.div_mod g size ltac:(lia)) as Dg;pose proof (Nat.mod_upper_bound g size ltac:(lia)) as Bg.
  set (a:=g mod size) in *;set (b:=g/size) in *.
  assert (B:b<tn) by (unfold b;apply Nat.Div0.div_lt_upper_bound;lia).
  assert (Asize:a<G) by (unfold size in Bg;lia).
  assert (R:((first+a)*tn+b)/tn=first+a) by (symmetry;apply (Nat.div_unique _ _ _ b);lia).
  assert (C:((first+a)*tn+b) mod tn=b) by (symmetry;apply (Nat.mod_unique _ _ (first+a));lia).
  assert (Q:(first+a)/G=q) by (unfold first;symmetry;apply (Nat.div_unique _ _ _ a);lia).
  split.
  - assert (first+size<=tr) by (unfold size;lia);nia.
  - rewrite R,C,Q;fold first;fold size.
    replace (first+a-first) with a by lia.
    unfold span in Ds;unfold first in *;nia.
Qed.

Lemma tm_order_slot_tile_in_raw : forall tile,tile<tr*tn ->
  tm_order_slot_in G tr tn tile<tr*tn /\ tm_order_tile_in G tr tn (tm_order_slot_in G tr tn tile)=tile.
Proof.
  intros tile Tile.
  unfold tm_order_tile_in,tm_order_slot_in;cbv zeta.
  pose proof (Nat.div_mod tile tn ltac:(lia)) as Dt;pose proof (Nat.mod_upper_bound tile tn ltac:(lia)) as Bt.
  set (r:=tile/tn) in *;set (c:=tile mod tn) in *.
  assert (Rr:r<tr) by (unfold r;apply Nat.Div0.div_lt_upper_bound;lia).
  pose proof (Nat.div_mod r G ltac:(lia)) as Dr;pose proof (Nat.mod_upper_bound r G ltac:(lia)) as Br.
  set (q:=r/G) in *.
  set (first:=q*G).
  set (size:=Nat.min (tr-first) G).
  assert (Off:r-first<size) by (unfold size,first;lia).
  assert (Fs:first+size<=tr) by (unfold size;lia).
  set (g:=c*size+(r-first)).
  assert (Gs:g<G*tn).
  { unfold g;assert (size<=G) by (unfold size;lia);nia. }
  assert (Sq:(first*tn+g)/(G*tn)=q) by (symmetry;apply (Nat.div_unique _ _ _ g);[exact Gs|unfold first;nia]).
  assert (Sm:(first*tn+g) mod (G*tn)=g) by (symmetry;apply (Nat.mod_unique _ _ q);[exact Gs|unfold first;nia]).
  assert (Gq:g/size=c) by (unfold g;symmetry;apply (Nat.div_unique _ _ _ (r-first));lia).
  assert (Gm:g mod size=r-first) by (unfold g;symmetry;apply (Nat.mod_unique _ _ c);lia).
  split.
  - assert (c*size+(r-first)<size*tn) by nia.
    unfold g in *;nia.
  - assert (E:first*tn+c*size+(r-first)=first*tn+g) by (unfold g;lia).
    rewrite E,Sq,Sm;fold first;fold size;rewrite Gq,Gm.
    replace (first+(r-first)) with r by (unfold first;lia).
    lia.
Qed.
End OrderIn.

Section Order.
Variables tr tn:nat.
Hypothesis Tn:0<tn.
Lemma tm_group_positive : 0<tm_group.
Proof. unfold tm_group;lia. Qed.

Lemma tm_order_tile_slot_raw : forall slot,slot<tr*tn ->
  tm_order_tile_of tr tn slot<tr*tn /\ tm_order_slot_of tr tn (tm_order_tile_of tr tn slot)=slot.
Proof. exact (tm_order_tile_slot_in_raw tm_group tr tn tm_group_positive Tn). Qed.

Lemma tm_order_slot_tile_raw : forall tile,tile<tr*tn ->
  tm_order_slot_of tr tn tile<tr*tn /\ tm_order_tile_of tr tn (tm_order_slot_of tr tn tile)=tile.
Proof. exact (tm_order_slot_tile_in_raw tm_group tr tn tm_group_positive Tn). Qed.
End Order.

(** The machine instances: on the scheduled tiles of a shape, tile and slot orders are inverse. *)
Lemma tm_group_of_positive : forall s t,0<tm_group_of s t.
Proof. intros;unfold tm_group_of,tm_group;destruct (tm_k_slicesb s);lia. Qed.
Theorem tm_order_tile_slot : forall s t rows slot,0<gt_tiles_n s t -> slot<sg_tiles s t rows ->
  tm_order_tile s t rows slot<sg_tiles s t rows /\ tm_order_slot s t rows (tm_order_tile s t rows slot)=slot.
Proof. intros;unfold tm_order_tile,tm_order_slot,sg_tiles in *;apply tm_order_tile_slot_in_raw;
  auto using tm_group_of_positive. Qed.
Theorem tm_order_slot_tile : forall s t rows tile,0<gt_tiles_n s t -> tile<sg_tiles s t rows ->
  tm_order_slot s t rows tile<sg_tiles s t rows /\ tm_order_tile s t rows (tm_order_slot s t rows tile)=tile.
Proof. intros;unfold tm_order_tile,tm_order_slot,sg_tiles in *;apply tm_order_slot_tile_in_raw;
  auto using tm_group_of_positive. Qed.

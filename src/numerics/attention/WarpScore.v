(** Pruned row/key bounds and the strict warp-tiled score. A score thread
    owns one (query,key) cell and performs its D FMAs in original order.
    The row owner subsequently reads only the live prefix. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.numerics Require Import PolicyOperations PolicyChains.
From Kcert.Numerics.attention Require Import SharedTile Tile64 MmaScore WarpPv.
Open Scope nat_scope.

Definition sdpa_warp_extent length origin := Nat.min 64 (length-origin).
Definition sdpa_warp_rows rows warp := Nat.min 32 (rows-Nat.min rows (32*warp)).
Definition sdpa_warp_read_width length qbase kbase qlane live :=
 if qlane<?sdpa_warp_extent length qbase then Nat.min 64 (live-kbase) else 0.

Theorem sdpa_warp_bounds : forall len origin warp r,
 sdpa_warp_extent len origin<=64 /\ sdpa_warp_rows (sdpa_warp_extent len origin) warp<=32 /\
 (r<sdpa_warp_rows (sdpa_warp_extent len origin) warp <->
    r<32 /\ 32*warp+r<sdpa_warp_extent len origin).
Proof. unfold sdpa_warp_rows,sdpa_warp_extent;intros;repeat split;lia. Qed.
Theorem sdpa_warp_read_live : forall len qbase kbase row live,
 qbase<len -> live<=len ->
 (row<sdpa_warp_extent len qbase ->
   sdpa_warp_read_width len qbase kbase row live=Nat.min 64 (live-kbase)) /\
 (sdpa_warp_extent len qbase<=row -> sdpa_warp_read_width len qbase kbase row live=0) /\
 (forall col,col<sdpa_warp_read_width len qbase kbase row live ->
   row<sdpa_warp_extent len qbase /\ col<sdpa_warp_extent len kbase).
Proof.
 intros len qbase kbase row live O L;unfold sdpa_warp_read_width.
 destruct (row<?sdpa_warp_extent len qbase) eqn:E.
 - apply Nat.ltb_lt in E;unfold sdpa_warp_extent in *;repeat split;lia.
 - apply Nat.ltb_ge in E;repeat split;lia.
Qed.

Theorem sdpa_warp_pruned_mma_writer : forall len qbase kbase row col,
 row<sdpa_warp_extent len qbase -> col<sdpa_warp_extent len kbase ->
 let warp:=row/32 in let mr:=(row mod 32)/16 in let nr:=col/8 in
 let lane:=Tf32MmaContraction.ptx_d_lane (row mod 16) (col mod 8) in
 let reg:=Tf32MmaContraction.ptx_d_register (row mod 16) (col mod 8) in
 16*mr<sdpa_warp_rows (sdpa_warp_extent len qbase) warp /\ 8*nr<sdpa_warp_extent len kbase /\
 sdpa_mma_row warp mr lane reg=row /\ sdpa_mma_col nr lane reg=col.
Proof.
 intros len qbase kbase row col R C;cbv zeta.
 assert (R64:row<64) by (unfold sdpa_warp_extent in R;lia).
 assert (C64:col<64) by (unfold sdpa_warp_extent in C;lia).
 destruct (sdpa_mma_score_covers row col R64 C64) as [_ [_ [_ [_ [_ [WriteR WriteC]]]]]].
 pose proof (Nat.div_mod row 32 ltac:(lia));pose proof (Nat.mod_upper_bound row 32 ltac:(lia)).
 pose proof (Nat.div_mod (row mod 32) 16 ltac:(lia));pose proof (Nat.div_mod col 8 ltac:(lia)).
 split;[apply (proj2 (proj2 (proj2 (sdpa_warp_bounds len qbase (row/32) (16*(row mod 32/16))))));split;lia|].
 split;[lia|auto].
Qed.

(** The cooperative K tile keeps the same global stage address and stores
    the word in a depth-major shared view. The row and depth divisions
    invert this permutation across all cells, including padded K rows. *)
Definition sdpa_warp_transpose dim slot := (slot mod dim)*64 + slot/dim.
Lemma sdpa_warp_mod : forall r d c,c<d -> (r*d+c) mod d=c.
Proof. intros;rewrite Nat.add_comm,Nat.Div0.mod_add,Nat.mod_small by lia;reflexivity. Qed.
Lemma sdpa_warp_transpose_cell : forall dim key d,0<dim -> key<64 -> d<dim ->
 sdpa_warp_transpose dim (key*dim+d)=d*64+key /\ d*64+key<64*dim.
Proof. intros;unfold sdpa_warp_transpose;rewrite sdpa_warp_mod by lia.
 rewrite Nat.div_add_l,Nat.div_small by lia;split;[lia|nia]. Qed.
Lemma sdpa_warp_transpose_inverse : forall dim slot,0<dim -> slot<64*dim ->
 let t:=sdpa_warp_transpose dim slot in
 t mod 64*dim+t/64=slot /\ t<64*dim.
Proof.
 intros d i D I;pose proof (Nat.div_mod i d ltac:(lia));pose proof (Nat.mod_upper_bound i d ltac:(lia)).
 assert (i/d<64) by (apply Nat.Div0.div_lt_upper_bound;nia).
 assert (E:((i mod d)*64+i/d)/64=i mod d).
 { apply Tf32MmaLayout.tc_div_eq with (r:=i/d);lia. }
 unfold sdpa_warp_transpose;cbv zeta;rewrite sdpa_warp_mod by lia;rewrite E;split;nia.
Qed.

Definition sdpa_warp_strict_dot dim row col (sq sk:nat->Z) :=
 policy_fma_chain (fun k=>sq (row*dim+k)) (fun k=>sk (k*64+col)) dim.

Theorem sdpa_warp_pruned_strict_writer : forall len qbase kbase row col,
 row<sdpa_warp_extent len qbase -> col<sdpa_warp_extent len kbase ->
 let warp:=row/32 in let sub:=row mod 32 in let strip:=col/32 in let lane:=col mod 32 in
 warp<2 /\ sub<sdpa_warp_rows (sdpa_warp_extent len qbase) warp /\
 32*strip<sdpa_warp_extent len kbase /\ lane<32 /\
 sdpa_pv_row warp sub=row /\ sdpa_pv_col strip lane=col.
Proof.
 intros len qbase kbase row col R C;cbv zeta;unfold sdpa_pv_row,sdpa_pv_col,sdpa_warp_rows,sdpa_warp_extent in *.
 pose proof (Nat.div_mod row 32 ltac:(lia));pose proof (Nat.div_mod col 32 ltac:(lia)).
 pose proof (Nat.mod_upper_bound row 32 ltac:(lia));pose proof (Nat.mod_upper_bound col 32 ltac:(lia));repeat split;lia.
Qed.

Theorem sdpa_warp_strict_dot_exact : forall dim row col sq sk q k,
 (forall d,d<dim -> sq (row*dim+d)=q d /\ sk (d*64+col)=k d) ->
 sdpa_warp_strict_dot dim row col sq sk=policy_fma_chain q k dim.
Proof.
 intros dim row col sq sk q k A;unfold sdpa_warp_strict_dot.
 apply sdpa_fma_ext;intros;apply A;assumption.
Qed.

Theorem sdpa_warp_staged_dot : forall len d pair qt kt row col q k sq sk,
 0<d -> row<sdpa_warp_extent len (64*qt) -> col<sdpa_warp_extent len (64*kt) ->
 (forall slot,slot<64*d -> sq slot=sdpa_stage_word q pair len d qt slot /\
     sk (sdpa_warp_transpose d slot)=sdpa_stage_word k pair len d kt slot) ->
 sdpa_warp_strict_dot d row col sq sk=policy_fma_chain
  (fun i=>q (sdpa_global_addr pair len d (64*qt+row) i))
  (fun i=>k (sdpa_global_addr pair len d (64*kt+col) i)) d.
Proof.
 intros len d pair qt kt r c q k sq sk D R C H;apply sdpa_warp_strict_dot_exact;intros i I.
 unfold sdpa_warp_extent in R,C.
 pose proof (proj1 (H (r*d+i) ltac:(nia))) as Q;pose proof (proj2 (H (c*d+i) ltac:(nia))) as K.
 rewrite (proj1 (sdpa_warp_transpose_cell d c i D ltac:(lia) I)) in K.
 unfold sdpa_stage_word in Q,K;rewrite Nat.div_add_l in Q,K by lia;rewrite Nat.div_small in Q,K by lia.
 rewrite sdpa_warp_mod in Q,K by lia;rewrite Nat.add_0_r in Q,K.
 assert (Qr:64*qt+r<len) by lia;assert (Kr:64*kt+c<len) by lia.
 rewrite (proj2 (Nat.ltb_lt _ _) Qr) in Q;rewrite (proj2 (Nat.ltb_lt _ _) Kr) in K;auto.
Qed.

(** The warp-striped PV update reads one shared numerator component per lane.
    Prove equality of the FP32 word to the existing masked attention update,
    including the order of its rounded operations. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.numerics Require Import PolicyOperations PolicyChains.
From Kcert.Numerics.attention Require Import TiledRow Tile64.
Open Scope nat_scope.

Definition sdpa_pv_row warp subrow := 32*warp+subrow.
Definition sdpa_pv_col strip lane := 32*strip+lane.
Definition sdpa_pv_step dim row col (weights values:nat->Z) j acc :=
 policy_fma (weights (row*64+j)) (values (j*dim+col)) acc.
Definition sdpa_pv_update dim warp subrow strip lane (widths:nat->nat) (acc weights values:nat->Z) :=
 let row:=sdpa_pv_row warp subrow in let col:=sdpa_pv_col strip lane in
 policy_fold (sdpa_pv_step dim row col weights values) (acc (row*dim+col)) (widths row).

Theorem sdpa_pv_ownership : forall dim row col,dim mod 32=0 -> row<64 -> col<dim ->
 row/32<2 /\ row mod 32<32 /\ col/32<dim/32 /\ col mod 32<32 /\
 sdpa_pv_row (row/32) (row mod 32)=row /\ sdpa_pv_col (col/32) (col mod 32)=col.
Proof.
 intros;unfold sdpa_pv_row,sdpa_pv_col;pose proof (Nat.div_mod row 32 ltac:(lia));
 pose proof (Nat.div_mod col 32 ltac:(lia));pose proof (Nat.div_mod dim 32 ltac:(lia));
 pose proof (Nat.mod_upper_bound row 32 ltac:(lia));pose proof (Nat.mod_upper_bound col 32 ltac:(lia));repeat split;lia.
Qed.
Theorem sdpa_pv_unique_writer : forall w r s l w' r' s' l',
 r<32 -> r'<32 -> l<32 -> l'<32 ->
 sdpa_pv_row w r=sdpa_pv_row w' r' -> sdpa_pv_col s l=sdpa_pv_col s' l' ->
 w=w' /\ r=r' /\ s=s' /\ l=l'.
Proof. unfold sdpa_pv_row,sdpa_pv_col;intros;repeat split;lia. Qed.

Theorem sdpa_pv_shared_bounds : forall dim row col key,
 row<64 -> col<dim -> key<64 ->
 row*64+key<4096 /\ key*dim+col<64*dim /\ row*dim+col<64*dim /\
 3*64*dim+row*64+key<3*64*dim+4096 /\
 3*64*dim+4096+row*dim+col<4*64*dim+4096 /\
 4*64*dim+4096+row<4*64*dim+4096+64.
Proof. intros;repeat split;nia. Qed.

(** The row owner publishes [width tile] and the weights only for its live
    keys. The lane-striped reader never evaluates any other key or its V
    component. Its initial shared word is the already rounded rescale of the
    previous tile's numerator. *)
Theorem sdpa_pv_tile_exact : forall dim warp subrow strip lane widths acc weights staged_v
 (width:nat->nat) (score value:nat->Z) tile previous,
 let row:=sdpa_pv_row warp subrow in let col:=sdpa_pv_col strip lane in
 widths row=width tile ->
 acc (row*dim+col)=policy_multiply previous (attention_factor width score tile) ->
 (forall j,j<width tile -> weights (row*64+j)=attention_weight width score tile j /\
      staged_v (j*dim+col)=value (attention_key width tile j)) ->
 sdpa_pv_update dim warp subrow strip lane widths acc weights staged_v=
 attention_tile width score value tile previous (width tile).
Proof.
 intros dim warp subrow strip lane widths acc weights staged_v width score value tile previous row col W A Cells.
 unfold sdpa_pv_update;fold row col;rewrite W,A;unfold attention_tile.
 assert (Eq:forall n,n<=width tile ->
 policy_fold (sdpa_pv_step dim row col weights staged_v)
    (policy_multiply previous (attention_factor width score tile)) n =
 policy_fold (fun j a=>policy_fma (attention_weight width score tile j) (value (attention_key width tile j)) a)
    (policy_multiply previous (attention_factor width score tile)) n).
 { induction n;intros H;[reflexivity|]. cbn [policy_fold];unfold sdpa_pv_step at 1.
   destruct (Cells n ltac:(lia)) as [X Y];rewrite X,Y,IHn by lia;reflexivity. }
 apply Eq;lia.
Qed.

Fixpoint sdpa_pv_run dim warp subrow strip lane (widths:nat->nat->nat)
 (acc:nat->Z->nat->Z) (weights staged_v:nat->nat->Z) tiles : Z :=
 match tiles with
 | O=>0%Z
 | S t=>let previous:=sdpa_pv_run dim warp subrow strip lane widths acc weights staged_v t in
    sdpa_pv_update dim warp subrow strip lane (widths t) (acc t previous) (weights t) (staged_v t)
 end.

Theorem sdpa_pv_all_tiles : forall dim warp subrow strip lane (width:nat->nat) (score value:nat->Z)
 (widths:nat->nat->nat) (acc:nat->Z->nat->Z) (weights staged_v:nat->nat->Z),
 let row:=sdpa_pv_row warp subrow in let col:=sdpa_pv_col strip lane in
 (forall t,widths t row=width t /\
  (forall previous,acc t previous (row*dim+col)=policy_multiply previous (attention_factor width score t)) /\
  (forall j,j<width t -> weights t (row*64+j)=attention_weight width score t j /\
     staged_v t (j*dim+col)=value (attention_key width t j))) ->
 forall tiles,sdpa_pv_run dim warp subrow strip lane widths acc weights staged_v tiles=
 attention_run width score value tiles.
Proof.
 intros dim w r s l width score value widths acc weights v row col P tiles;induction tiles as [|t IH];[reflexivity|].
 destruct (P t) as [W [A C]]. cbn [sdpa_pv_run attention_run];rewrite IH.
 eapply sdpa_pv_tile_exact;[exact W|apply A|exact C].
Qed.

(** The flattened retained row uses the original NCDHW plane for the
    convolution bias and the final spatial coordinate for the affine views. *)
From Stdlib Require Import Arith.PeanoNat Lia.

Definition retained_layernorm_offset groups width plane row column :=
  (plane*groups+row)*width+column.

Theorem retained_layernorm_axes : forall groups width channels plane row column,
  row<groups -> column<width -> 0<channels ->
  let index:=retained_layernorm_offset groups width plane row column in
  (index/(groups*width)) mod channels=plane mod channels /\
  index mod width=column /\ plane mod channels<channels.
Proof.
  intros groups width channels plane row column Row Column Channels.
  unfold retained_layernorm_offset. cbn beta zeta.
  assert (PlaneWidth:groups*width<>0) by nia.
  assert (Prefix:(S row*width<=groups*width)) by (apply Nat.mul_le_mono_r;lia).
  cbn [Nat.mul] in Prefix.
  assert (Local:row*width+column<groups*width) by lia.
  split.
  - replace ((plane*groups+row)*width+column) with ((row*width+column)+plane*(groups*width)) by nia.
    rewrite Nat.div_add by exact PlaneWidth. rewrite Nat.div_small by exact Local.
    reflexivity.
  - split.
    + rewrite (Nat.add_comm ((plane*groups+row)*width) column),Nat.Div0.mod_add.
      now apply Nat.mod_small.
    + apply Nat.mod_upper_bound;lia.
Qed.

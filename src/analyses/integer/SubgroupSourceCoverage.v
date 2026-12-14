(** Row/column coverage of the actual scalar output trace is exactly the
    contiguous logical output domain used by the warp ownership model. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Analyses Require Import halfdot.HalfDotLoopCoverage integer.SubgroupSourceExecution integer.SubgroupSourceWrites.
Import ListNotations.
Open Scope nat_scope.
Lemma subgroup_map_flat_map:forall(A B C:Type)(f:B->C)(g:A->list B)xs,
 map f(flat_map g xs)=flat_map(fun x=>map f(g x))xs.
Proof. intros A B C f g xs;induction xs;cbn;[reflexivity|rewrite map_app,IHxs;reflexivity]. Qed.
Lemma subgroup_flat_map_map:forall(A B C:Type)(f:B->list C)(g:A->B)xs,
 flat_map f(map g xs)=flat_map(fun x=>f(g x))xs.
Proof. intros A B C f g xs;induction xs;cbn;[reflexivity|rewrite IHxs;reflexivity]. Qed.
Lemma subgroup_map_offset_seq:forall count first base,
 map(fun index=>base+index)(seq first count)=seq(base+first)count.
Proof.
 induction count;intros;cbn[seq map];[reflexivity|rewrite IHcount;f_equal;f_equal;lia].
Qed.
Lemma subgroup_flat_rectangle_seq:forall rows start cols,
 flat_map(fun row=>map(fun col=>row*cols+col)(seq 0 cols))(seq start rows)=seq(start*cols)(rows*cols).
Proof.
 induction rows;intros start cols;[reflexivity|].
 cbn[seq flat_map];rewrite subgroup_map_offset_seq,IHrows,Nat.add_0_r.
 replace(S start*cols)with(start*cols+cols)by nia.
 change(seq(start*cols)cols++seq(start*cols+cols)(rows*cols)=seq(start*cols)(cols+rows*cols)).
 symmetry;apply seq_app.
Qed.
Lemma subgroup_source_z_indices:forall count start,
 half_dot_iteration_indices(Z.of_nat start)count=map Z.of_nat(seq start count).
Proof.
 induction count;intros;cbn[half_dot_iteration_indices seq map];[reflexivity|].
 replace(Z.of_nat start+1)%Z with(Z.of_nat(S start))by lia.
 rewrite IHcount;reflexivity.
Qed.
Lemma subgroup_source_nat_coordinate:forall group cols column,
 Z.to_nat(Z.of_nat group*Z.of_nat cols+Z.of_nat column)=group*cols+column.
Proof. intros;rewrite <-Nat2Z.inj_mul,<-Nat2Z.inj_add,Nat2Z.id;reflexivity. Qed.
Theorem subgroup_source_coordinates_complete:forall events groups cols,
 (0<=groups)%Z ->(0<=cols)%Z ->
 map(fun event=>(source_event_group event,source_event_column event))events=
 flat_map(fun group=>map(fun column=>(group,column))(half_dot_iteration_indices 0(Z.to_nat cols)))
  (half_dot_iteration_indices 0(Z.to_nat groups)) ->
 map(subgroup_source_output cols)events=seq 0(Z.to_nat groups*Z.to_nat cols).
Proof.
 intros events groups cols Groups Cols Coordinates.
 assert(AsPairs:map(subgroup_source_output cols)events=
  map(fun coordinate=>Z.to_nat(fst coordinate*cols+snd coordinate)%Z)
   (map(fun event=>(source_event_group event,source_event_column event))events)).
 { rewrite map_map;reflexivity. }
 rewrite AsPairs,Coordinates.
 replace 0%Z with(Z.of_nat 0)by reflexivity;rewrite !subgroup_source_z_indices.
 rewrite subgroup_map_flat_map,subgroup_flat_map_map.
 transitivity(flat_map(fun group=>map(fun column=>group*Z.to_nat cols+column)(seq 0(Z.to_nat cols)))(seq 0(Z.to_nat groups))).
 - apply flat_map_ext;intros group;rewrite !map_map;apply map_ext;intros column;cbn[fst snd].
   rewrite <-(Z2Nat.id cols Cols)at 1;apply subgroup_source_nat_coordinate.
 - apply subgroup_flat_rectangle_seq.
Qed.

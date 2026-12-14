(** Active private slots enumerate the actual finite source rectangle in
    row/column order. Inactive slots are excluded by the real guard test. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Analyses Require Import staging.FinitePointEnumeration.
Import ListNotations.
Open Scope Z_scope.
Definition axis_member_coordinate origin stride index:=origin+Z.of_nat index*stride.
Theorem active_axis_is_filtered_indices : forall count first origin upper stride,
 active_axis_members count(axis_member_coordinate origin stride first)upper stride=
 map(axis_member_coordinate origin stride)
  (filter(fun index=>axis_member_coordinate origin stride index<?upper)(seq first count)).
Proof.
 induction count as[|count IH];intros first origin upper stride;[reflexivity|].
 cbn[active_axis_members seq filter map].
 assert(Next:axis_member_coordinate origin stride first+stride=axis_member_coordinate origin stride(S first))
  by(unfold axis_member_coordinate;rewrite Nat2Z.inj_succ;ring).
 rewrite Next,IH;destruct(axis_member_coordinate origin stride first<?upper);reflexivity.
Qed.
Definition all_rectangle_points row_count column_count ro rs co cs:=
 flat_map(fun row=>map(fun column=>(axis_member_coordinate ro rs row,axis_member_coordinate co cs column))(seq 0 column_count))
  (seq 0 row_count).
Definition point_is_active rows columns point:=(fst point<?rows)&&(snd point<?columns).
Lemma filter_rectangle_row : forall indices row co cs rows columns,
 filter(point_is_active rows columns)(map(fun column=>(row,axis_member_coordinate co cs column))indices)=
 if row<?rows then map(fun column=>(row,axis_member_coordinate co cs column))
  (filter(fun column=>axis_member_coordinate co cs column<?columns)indices)else[].
Proof.
 induction indices as[|column indices IH];intros row co cs rows columns;unfold point_is_active in *;cbn[filter map fst snd];
 destruct(row<?rows)eqn:Active;cbn[andb];try reflexivity;
 rewrite IH,Active;cbn;destruct(axis_member_coordinate co cs column<?columns);reflexivity.
Qed.
Lemma active_rectangle_from_index_grid : forall indices column_count ro rs co cs rows columns,
 filter(point_is_active rows columns)
  (flat_map(fun row=>map(fun column=>(axis_member_coordinate ro rs row,axis_member_coordinate co cs column))(seq 0 column_count))indices)=
 flat_map(fun row=>map(fun column=>(axis_member_coordinate ro rs row,column))
  (active_axis_members column_count co columns cs))
  (filter(fun row=>axis_member_coordinate ro rs row<?rows)indices).
Proof.
 induction indices as[|row indices IH];intros column_count ro rs co cs rows columns;[reflexivity|].
 cbn[flat_map filter];rewrite filter_app,filter_rectangle_row,IH.
 pose proof(active_axis_is_filtered_indices column_count 0 co columns cs)as Axis.
 unfold axis_member_coordinate at 1 in Axis;rewrite Z.mul_0_l,Z.add_0_r in Axis.
 rewrite Axis.
 destruct(axis_member_coordinate ro rs row<?rows);cbn[flat_map];[|reflexivity].
 rewrite map_map;reflexivity.
Qed.
Theorem filtered_private_grid_is_active_source_rectangle : forall row_count column_count ro rs co cs rows columns,
 filter(point_is_active rows columns)(all_rectangle_points row_count column_count ro rs co cs)=
 active_rectangle_members row_count column_count ro rows rs co columns cs.
Proof.
 intros;unfold all_rectangle_points,active_rectangle_members.
 rewrite active_rectangle_from_index_grid.
 pose proof(active_axis_is_filtered_indices row_count 0 ro rows rs)as Axis.
 unfold axis_member_coordinate at 1 in Axis;rewrite Z.mul_0_l,Z.add_0_r in Axis.
 rewrite Axis.
 rewrite !flat_map_concat_map,map_map;reflexivity.
Qed.

Lemma map_add_indices : forall count first offset,
 map(fun index=>(offset+index)%nat)(seq first count)=seq(offset+first)%nat count.
Proof.
 induction count as[|count IH];intros first offset;[reflexivity|].
 cbn[seq map];rewrite IH;replace(offset+S first)%nat with(S(offset+first))%nat by lia;reflexivity.
Qed.
Lemma flatten_sequence_rows : forall rows columns first,
 flat_map(fun row=>seq(row*columns)%nat columns)(seq first rows)=seq(first*columns)%nat(rows*columns)%nat.
Proof.
 induction rows as[|rows IH];intros columns first;[reflexivity|].
 cbn[seq flat_map];rewrite IH.
 replace(S first*columns)%nat with(first*columns+columns)%nat by nia.
 rewrite <-seq_app;replace(columns+rows*columns)%nat with(S rows*columns)%nat by nia;reflexivity.
Qed.
Lemma flattened_private_indices : forall rows columns,
 flat_map(fun row=>map(fun column=>(row*columns+column)%nat)(seq 0 columns))(seq 0 rows)=seq 0(rows*columns)%nat.
Proof.
 intros;replace(seq 0(rows*columns)%nat)with(seq(0*columns)%nat(rows*columns)%nat)by reflexivity.
 rewrite <-flatten_sequence_rows.
 apply flat_map_ext;intros row;rewrite map_add_indices,Nat.add_0_r;reflexivity.
Qed.
Lemma map_flattened_lists{A B C}:forall(f:B->C)(g:A->list B)indices,
 map f(flat_map g indices)=flat_map(fun index=>map f(g index))indices.
Proof. intros f g indices;induction indices;[reflexivity|];cbn[flat_map map];rewrite map_app,IHindices;reflexivity. Qed.
Definition flat_member_point columns ro rs co cs member:=
 (axis_member_coordinate ro rs(member/columns)%nat,axis_member_coordinate co cs(member mod columns)%nat).
Lemma actual_flat_member_point : forall row columns column ro rs co cs,
 (column<columns)%nat->flat_member_point columns ro rs co cs(row*columns+column)%nat=
 (axis_member_coordinate ro rs row,axis_member_coordinate co cs column).
Proof.
 intros;unfold flat_member_point.
 rewrite Nat.div_add_l by lia;rewrite Nat.div_small by exact H;rewrite Nat.add_0_r.
 assert(Mod:((row*columns+column)mod columns)%nat=column).
 { symmetry;apply Nat.mod_unique with(q:=row);[exact H|nia]. }
 rewrite Mod;reflexivity.
Qed.
Theorem actual_flat_private_grid : forall row_count column_count ro rs co cs,
 map(flat_member_point column_count ro rs co cs)(seq 0(row_count*column_count)%nat)=
 all_rectangle_points row_count column_count ro rs co cs.
Proof.
 intros;rewrite <-flattened_private_indices,map_flattened_lists;unfold all_rectangle_points.
 apply flat_map_ext;intros row;rewrite map_map;apply map_ext_in;intros column Member.
 apply actual_flat_member_point;apply in_seq in Member;lia.
Qed.
Theorem actual_flat_active_private_grid : forall row_count column_count ro rs co cs rows columns,
 filter(point_is_active rows columns)(map(flat_member_point column_count ro rs co cs)(seq 0(row_count*column_count)%nat))=
 active_rectangle_members row_count column_count ro rows rs co columns cs.
Proof. intros;rewrite actual_flat_private_grid;apply filtered_private_grid_is_active_source_rectangle. Qed.

Lemma map_filtered_points{A B}:forall(f:A->B)(keep:B->bool)indices,
 map f(filter(fun index=>keep(f index))indices)=filter keep(map f indices).
Proof. intros f keep indices;induction indices;cbn[filter map];[reflexivity|].
 destruct(keep(f a));cbn[map];rewrite IHindices;reflexivity. Qed.
Definition active_flat_member_indices row_count column_count ro rs co cs rows columns:=
 filter(fun index=>point_is_active rows columns(flat_member_point column_count ro rs co cs index))(seq 0(row_count*column_count)%nat).
Theorem actual_selected_indices_are_source_points : forall row_count column_count ro rs co cs rows columns,
 map(flat_member_point column_count ro rs co cs)(active_flat_member_indices row_count column_count ro rs co cs rows columns)=
 active_rectangle_members row_count column_count ro rows rs co columns cs.
Proof. intros;unfold active_flat_member_indices;rewrite map_filtered_points;apply actual_flat_active_private_grid. Qed.

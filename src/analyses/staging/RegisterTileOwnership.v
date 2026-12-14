(** * Exact private output ownership for finite register tiles.
    Each block's local output rectangle has one thread/member owner. The
    arithmetic callback and source memory layout do not occur in this law. *)
From Stdlib Require Import ZArith.ZArith Lia.
Open Scope Z_scope.
Definition register_tile_row lane_rows lane_columns thread member_row :=
 thread/lane_columns+member_row*lane_rows.
Definition register_tile_column lane_columns thread member_column :=
 thread mod lane_columns+member_column*lane_columns.
Definition register_tile_thread lane_rows lane_columns row column :=
 (row mod lane_rows)*lane_columns+column mod lane_columns.

Lemma register_tile_thread_bounds : forall lane_rows lane_columns row column,
 0<lane_rows->0<lane_columns->
 0<=register_tile_thread lane_rows lane_columns row column<lane_rows*lane_columns.
Proof.
 intros;unfold register_tile_thread.
 pose proof(Z.mod_pos_bound row lane_rows H);pose proof(Z.mod_pos_bound column lane_columns H0);nia.
Qed.
Lemma register_tile_thread_row : forall lane_rows lane_columns row column,
 0<lane_rows->0<lane_columns->
 register_tile_thread lane_rows lane_columns row column/lane_columns=row mod lane_rows.
Proof.
 intros;unfold register_tile_thread;rewrite Z.div_add_l by lia.
 rewrite Z.div_small by(apply Z.mod_pos_bound;lia);lia.
Qed.
Lemma register_tile_thread_column : forall lane_rows lane_columns row column,
 0<lane_rows->0<lane_columns->
 register_tile_thread lane_rows lane_columns row column mod lane_columns=column mod lane_columns.
Proof.
 intros;unfold register_tile_thread;rewrite Z.add_mod,Z.mul_mod,Z.mod_same by lia.
 rewrite Z.mul_0_r,Z.mod_0_l,Z.add_0_l by lia;repeat rewrite Z.mod_mod by lia;reflexivity.
Qed.
Lemma register_tile_local_bounds : forall lane_rows lane_columns member_rows member_columns thread row column,
 0<lane_rows->0<lane_columns->0<member_rows->0<member_columns->
 0<=thread<lane_rows*lane_columns->0<=row<member_rows->0<=column<member_columns->
 0<=register_tile_row lane_rows lane_columns thread row<lane_rows*member_rows /\
 0<=register_tile_column lane_columns thread column<lane_columns*member_columns.
Proof.
 intros lane_rows lane_columns member_rows member_columns thread row column Rows Columns MembersRows MembersColumns Thread Row Column.
 unfold register_tile_row,register_tile_column.
 assert(Quotient:0<=thread/lane_columns<lane_rows).
 { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
 pose proof(Z.mod_pos_bound thread lane_columns Columns);split;nia.
Qed.
Lemma register_tile_output_coverage : forall lane_rows lane_columns member_rows member_columns row column,
 0<lane_rows->0<lane_columns->0<member_rows->0<member_columns->
 0<=row<lane_rows*member_rows->0<=column<lane_columns*member_columns->
 exists thread member_row member_column,
 0<=thread<lane_rows*lane_columns /\0<=member_row<member_rows /\0<=member_column<member_columns /\
 register_tile_row lane_rows lane_columns thread member_row=row /\
 register_tile_column lane_columns thread member_column=column.
Proof.
 intros lane_rows lane_columns member_rows member_columns row column Rows Columns MembersRows MembersColumns Row Column.
 exists(register_tile_thread lane_rows lane_columns row column),(row/lane_rows),(column/lane_columns).
 split;[apply register_tile_thread_bounds;assumption|].
 split;[split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]|].
 split;[split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]|].
 unfold register_tile_row,register_tile_column.
 rewrite register_tile_thread_row,register_tile_thread_column by assumption.
 pose proof(Z.div_mod row lane_rows ltac:(lia));pose proof(Z.div_mod column lane_columns ltac:(lia));split;nia.
Qed.
Lemma register_tile_output_injective : forall lane_rows lane_columns first_thread first_row first_column second_thread second_row second_column,
 0<lane_rows->0<lane_columns->
 0<=first_thread<lane_rows*lane_columns->0<=second_thread<lane_rows*lane_columns->
 register_tile_row lane_rows lane_columns first_thread first_row=register_tile_row lane_rows lane_columns second_thread second_row->
 register_tile_column lane_columns first_thread first_column=register_tile_column lane_columns second_thread second_column->
 first_thread=second_thread /\ first_row=second_row /\ first_column=second_column.
Proof.
 intros lane_rows lane_columns first_thread first_row first_column second_thread second_row second_column Rows Columns First Second SameRow SameColumn.
 unfold register_tile_row in SameRow;unfold register_tile_column in SameColumn.
 assert(FirstQuotient:0<=first_thread/lane_columns<lane_rows).
 { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
 assert(SecondQuotient:0<=second_thread/lane_columns<lane_rows).
 { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
 assert(MemberRow:first_row=second_row)by nia.
 assert(Quotient:first_thread/lane_columns=second_thread/lane_columns)by nia.
 pose proof(Z.mod_pos_bound first_thread lane_columns Columns).
 pose proof(Z.mod_pos_bound second_thread lane_columns Columns).
 assert(MemberColumn:first_column=second_column)by nia.
 assert(Remainder:first_thread mod lane_columns=second_thread mod lane_columns)by nia.
 pose proof(Z.div_mod first_thread lane_columns ltac:(lia));pose proof(Z.div_mod second_thread lane_columns ltac:(lia));repeat split;nia.
Qed.

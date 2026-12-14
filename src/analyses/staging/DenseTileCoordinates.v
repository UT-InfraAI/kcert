(** * Shared/register tile coordinates derived from finite positive geometry.
    Copy ownership and precise padded-scratch read sets are independent of the
    floating callback. Padding cells are deliberately excluded from the image. *)
From Stdlib Require Import ZArith.ZArith Lia.
Open Scope Z_scope.
Definition tile_copy_linear threads copy lane := copy*threads+lane.
Definition tile_copy_row width linear := linear/width.
Definition tile_copy_column width linear := linear mod width.
Definition padded_tile_slot width padding row column := row*(width+padding)+column.
Definition tile_copy_rounds elements threads := (elements+threads-1)/threads.

Lemma tile_copy_decompose : forall threads linear,
 0<threads->0<=linear->
 tile_copy_linear threads(linear/threads)(linear mod threads)=linear /\
 0<=linear/threads /\ 0<=linear mod threads<threads.
Proof.
 intros threads linear Positive Nonnegative.
 unfold tile_copy_linear;pose proof(Z.div_mod linear threads ltac:(lia));
 pose proof(Z.mod_pos_bound linear threads Positive);split;[lia|split;[apply Z.div_pos;lia|assumption]].
Qed.
Lemma tile_copy_owner_unique : forall threads first_copy first_lane second_copy second_lane,
 0<threads->0<=first_lane<threads->0<=second_lane<threads->
 tile_copy_linear threads first_copy first_lane=tile_copy_linear threads second_copy second_lane->
 first_copy=second_copy /\ first_lane=second_lane.
Proof.
 intros threads first_copy first_lane second_copy second_lane Positive First Second Equal.
 unfold tile_copy_linear in Equal.
 assert(Same:first_copy=second_copy)by nia;subst;split;[reflexivity|nia].
Qed.
Lemma tile_copy_rounds_cover : forall elements threads linear,
 0<threads->0<=linear<elements->0<=linear/threads<tile_copy_rounds elements threads.
Proof.
 intros elements threads linear Positive Range;unfold tile_copy_rounds.
 split;[apply Z.div_pos;lia|].
 apply Z.div_lt_upper_bound;[exact Positive|].
 pose proof(Z.mod_pos_bound linear threads Positive).
 pose proof(Z.div_mod linear threads ltac:(lia)).
 pose proof(Z.mod_pos_bound(elements+threads-1)threads Positive).
 pose proof(Z.div_mod(elements+threads-1)threads ltac:(lia)).
 nia.
Qed.
Lemma tile_copy_active_coordinates : forall rows width linear,
 0<rows->0<width->0<=linear<rows*width->
 0<=tile_copy_row width linear<rows /\
 0<=tile_copy_column width linear<width /\
 tile_copy_row width linear*width+tile_copy_column width linear=linear.
Proof.
 intros rows width linear Rows Width Range;unfold tile_copy_row,tile_copy_column.
 pose proof(Z.mod_pos_bound linear width Width);pose proof(Z.div_mod linear width ltac:(lia)).
 split;[split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]|auto;nia].
Qed.
Lemma padded_tile_slot_range : forall rows width padding row column,
 0<rows->0<width->0<=padding->0<=row<rows->0<=column<width->
 0<=padded_tile_slot width padding row column<rows*(width+padding).
Proof. intros;unfold padded_tile_slot;nia. Qed.
Lemma padded_tile_slot_row : forall width padding row column,
 0<width->0<=padding->0<=column<width->
 padded_tile_slot width padding row column/(width+padding)=row.
Proof.
 intros width padding row column Width Padding Column;unfold padded_tile_slot.
 rewrite Z.div_add_l by lia;rewrite Z.div_small by lia;lia.
Qed.
Lemma padded_tile_slot_column : forall width padding row column,
 0<width->0<=padding->0<=column<width->
 padded_tile_slot width padding row column mod(width+padding)=column.
Proof.
 intros width padding row column Width Padding Column;unfold padded_tile_slot.
 rewrite Z.add_mod by lia;rewrite Z.mul_mod by lia;rewrite Z.mod_same by lia.
 rewrite Z.mul_0_r,Z.mod_0_l by lia;rewrite Z.add_0_l,Z.mod_mod by lia;apply Z.mod_small;lia.
Qed.
Lemma padded_tile_slot_injective : forall width padding first_row first_column second_row second_column,
 0<width->0<=padding->0<=first_column<width->0<=second_column<width->
 padded_tile_slot width padding first_row first_column=padded_tile_slot width padding second_row second_column->
 first_row=second_row /\ first_column=second_column.
Proof.
 intros width padding first_row first_column second_row second_column Width Padding First Second Equal.
 assert(Rows:first_row=second_row).
 { apply(f_equal(fun slot=>slot/(width+padding)))in Equal.
   rewrite !padded_tile_slot_row in Equal by assumption;exact Equal. }
 subst second_row;unfold padded_tile_slot in Equal;split;[reflexivity|lia].
Qed.
Lemma padded_tile_copy_exact_image : forall rows width padding threads row column,
 0<rows->0<width->0<=padding->0<threads->0<=row<rows->0<=column<width->
 exists copy lane,
 0<=copy<tile_copy_rounds(rows*width)threads /\ 0<=lane<threads /\
 tile_copy_linear threads copy lane=row*width+column /\
 padded_tile_slot width padding(tile_copy_row width(tile_copy_linear threads copy lane))
  (tile_copy_column width(tile_copy_linear threads copy lane))=padded_tile_slot width padding row column.
Proof.
 intros rows width padding threads row column Rows Width Padding Threads Row Column.
 set(linear:=row*width+column).
 assert(Range:0<=linear<rows*width)by(unfold linear;nia).
 exists(linear/threads),(linear mod threads).
 destruct(tile_copy_decompose threads linear Threads ltac:(lia))as[Linear[Copy Lane]].
 split;[apply tile_copy_rounds_cover;assumption|split;[exact Lane|split;[exact Linear|]]].
 rewrite Linear;unfold tile_copy_row,tile_copy_column,linear.
 rewrite Z.div_add_l by lia;rewrite Z.div_small by lia;rewrite Z.add_0_r.
 unfold padded_tile_slot;f_equal.
 rewrite Z.add_mod by lia;rewrite Z.mul_mod by lia;rewrite Z.mod_same by lia.
 rewrite Z.mul_0_r,Z.mod_0_l by lia;rewrite Z.add_0_l,Z.mod_mod by lia;apply Z.mod_small;lia.
Qed.
Lemma padded_tile_copy_never_reads_padding : forall rows width padding linear,
 0<rows->0<width->0<=padding->0<=linear<rows*width->
 padded_tile_slot width padding(tile_copy_row width linear)(tile_copy_column width linear)mod(width+padding)<width.
Proof.
 intros rows width padding linear Rows Width Padding Range.
 destruct(tile_copy_active_coordinates rows width linear Rows Width Range)as[Row[Column Linear]].
 rewrite padded_tile_slot_column by assumption;lia.
Qed.

(** The local reduction bound excludes padded zero arithmetic. *)
Definition ordered_tile_inner_limit width active base := Z.min width(active-base).
Lemma ordered_tile_actual_inner_range : forall width active base offset,
 0<width->0<=base<=active->
 (0<=offset<ordered_tile_inner_limit width active base <->
  0<=offset<width /\ base+offset<active).
Proof. intros;unfold ordered_tile_inner_limit;pose proof(Z.le_min_l width(active-base));pose proof(Z.le_min_r width(active-base));split;[lia|intros;split;[lia|apply Z.min_glb_lt;lia]]. Qed.
Lemma ordered_tile_empty_limit : forall width active,
 0<=width->ordered_tile_inner_limit width active active=0.
Proof. intros;unfold ordered_tile_inner_limit;replace(active-active)with 0 by lia;apply Z.min_r;lia. Qed.

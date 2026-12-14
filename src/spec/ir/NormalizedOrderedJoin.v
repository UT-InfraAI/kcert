(** Paired native annotations retain one primitive each. Their cross-thread
    preconditions are checked over the complete enclosing function. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From Kcert.Spec.ir Require Import NormalizedPrimitive.
Import ListNotations.
Record normalized_ordered_join := {
 ordered_join_groups:nat; ordered_join_shared_levels:nat; ordered_join_shuffle_levels:nat;
 ordered_join_view:nat; ordered_join_row:nat;
 ordered_join_first_guard:nat; ordered_join_second_guard:nat; ordered_join_condition:nat;
 ordered_join_producer_base:nat; ordered_join_consumer_base:nat;
 ordered_join_anchor:normalized_primitive; ordered_join_root:normalized_primitive;
 (** Words per output (32 or 64), the published word stride between tree
     lanes, and the checked physical block size. *)
 ordered_join_words:nat; ordered_join_stride:nat; ordered_join_block:nat
}.
Inductive ordered_join_side:=OrderedJoinProducer|OrderedJoinConsumer.
Definition ordered_join_expansion side join:=
 [match side with OrderedJoinProducer=>ordered_join_anchor join|OrderedJoinConsumer=>ordered_join_root join end].
Definition ordered_join_fresh_base side join:=match side with
 |OrderedJoinProducer=>ordered_join_producer_base join|OrderedJoinConsumer=>ordered_join_consumer_base join end.
Definition ordered_join_shapeb (side:ordered_join_side) join:=
 existsb(fun triple=>let '(words,(groups,shared,shuffle)):=triple in
 Nat.eqb(ordered_join_words join)words&&
 Nat.eqb(ordered_join_groups join)groups&&Nat.eqb(ordered_join_shared_levels join)shared&&
 Nat.eqb(ordered_join_shuffle_levels join)shuffle)
 (map(pair 32)[(1,0,5);(2,1,4);(4,2,3);(8,3,2);(16,4,1);(32,5,0)]++
  map(pair 64)[(1,1,5);(2,2,4);(4,3,3);(8,4,2);(16,5,1);(32,6,0)])&&
 Nat.ltb 0(ordered_join_stride join)&&
 Nat.eqb(Nat.modulo(ordered_join_block join)32)0&&Nat.leb 32(ordered_join_block join)&&
 Nat.leb(ordered_join_block join)1024.
Definition fresh_ordered_join side base join:normalized_ordered_join:={|
 ordered_join_groups:=ordered_join_groups join;ordered_join_shared_levels:=ordered_join_shared_levels join;
 ordered_join_shuffle_levels:=ordered_join_shuffle_levels join;ordered_join_view:=ordered_join_view join;
 ordered_join_row:=ordered_join_row join;ordered_join_first_guard:=ordered_join_first_guard join;
 ordered_join_second_guard:=ordered_join_second_guard join;ordered_join_condition:=ordered_join_condition join;
 ordered_join_producer_base:=match side with OrderedJoinProducer=>base|OrderedJoinConsumer=>ordered_join_producer_base join end;
 ordered_join_consumer_base:=match side with OrderedJoinConsumer=>base|OrderedJoinProducer=>ordered_join_consumer_base join end;
 ordered_join_anchor:=ordered_join_anchor join;ordered_join_root:=ordered_join_root join;
 ordered_join_words:=ordered_join_words join;ordered_join_stride:=ordered_join_stride join;
 ordered_join_block:=ordered_join_block join|}.

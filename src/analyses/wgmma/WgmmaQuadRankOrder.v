(** Lexicographic ordered-type instances for a floating-point rank and channel index. *)
From Stdlib Require Import Structures.Orders Structures.OrdersEx Structures.GenericMinMax.

Module ExponentMantissa := PairOrderedType Z_as_OT Z_as_OT.
Module FloatRank := PairOrderedType Z_as_OT ExponentMantissa.
Module IndexedRank := PairOrderedType FloatRank Nat_as_OT.
Module RankOrder := OT_to_Full IndexedRank.
Module RankMin := GenericMinMax.GenericMinMax RankOrder.
Module RankLaws := MinMaxProperties RankOrder RankMin.

(** Static paired-decode checks bind source loads, bit slices and native inputs. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar NormalizedInt4Pair.
From Kcert.Analyses Require Import affine.EuclideanAffine affine.AffineScalarEvaluation affine.AffineValueRelations readonly.ReadonlyLoadFacts correspondence.SourceLoadedBits correspondence.SourceScalarState int4.PackedInt4SourceDecode.
Import ListNotations.
Definition int4_pair_layout_guard box state packet low high word_low word_high zero_low zero_high:=
 Nat.eqb(int4_pair_word packet)(source_int4_word low)&&
 Nat.eqb(int4_pair_zero packet)(source_int4_zero low)&&
 Nat.eqb(int4_pair_shift packet)(source_int4_shift low)&&
 source_load_equalb(source_affine state)(source_aliases state)(load_fact_view word_low)(load_fact_indices word_low)
 (load_fact_view word_high)(load_fact_indices word_high)&&
 source_load_equalb(source_affine state)(source_aliases state)(load_fact_view zero_low)(load_fact_indices zero_low)
 (load_fact_view zero_high)(load_fact_indices zero_high)&&
 typed_affine_constantb(source_affine state)(source_int4_mask low)(Integer W32)15&&
 typed_affine_constantb(source_affine state)(source_int4_zero_mask low)(Integer W32)15&&
 typed_affine_constantb(source_affine state)(source_int4_mask high)(Integer W32)15&&
 typed_affine_constantb(source_affine state)(source_int4_zero_mask high)(Integer W32)15&&
 source_value_equalb(source_affine state)(source_aliases state)(source_int4_shift low)(source_int4_zero_shift low)&&
 source_value_equalb(source_affine state)(source_aliases state)(source_int4_shift high)(source_int4_zero_shift high)&&
 typed_affine_bit_pairb box(source_affine state)(source_int4_shift low)(source_int4_shift high).
Record checked_int4_pair_layout box state packet:={
 ipl_low:source_int4_lane;ipl_high:source_int4_lane;
 ipl_word_low:source_load_fact;ipl_word_high:source_load_fact;
 ipl_zero_low:source_load_fact;ipl_zero_high:source_load_fact;
 ipl_decode_low:decode_source_int4_lane(source_scalars state)(int4_pair_low_source packet)=Some ipl_low;
 ipl_decode_high:decode_source_int4_lane(source_scalars state)(int4_pair_high_source packet)=Some ipl_high;
 ipl_find_word_low:find_source_load_definition(source_loads state)(source_int4_word ipl_low)=Some ipl_word_low;
 ipl_find_word_high:find_source_load_definition(source_loads state)(source_int4_word ipl_high)=Some ipl_word_high;
 ipl_find_zero_low:find_source_load_definition(source_loads state)(source_int4_zero ipl_low)=Some ipl_zero_low;
 ipl_find_zero_high:find_source_load_definition(source_loads state)(source_int4_zero ipl_high)=Some ipl_zero_high;
 ipl_guard:int4_pair_layout_guard box state packet ipl_low ipl_high ipl_word_low ipl_word_high ipl_zero_low ipl_zero_high=true
}.
Definition certify_int4_pair_layout box state packet:option(checked_int4_pair_layout box state packet).
Proof.
 destruct(decode_source_int4_lane(source_scalars state)(int4_pair_low_source packet))as[low|]eqn:Low;[|exact None].
 destruct(decode_source_int4_lane(source_scalars state)(int4_pair_high_source packet))as[high|]eqn:High;[|exact None].
 destruct(find_source_load_definition(source_loads state)(source_int4_word low))as[wl|]eqn:WL;[|exact None].
 destruct(find_source_load_definition(source_loads state)(source_int4_word high))as[wh|]eqn:WH;[|exact None].
 destruct(find_source_load_definition(source_loads state)(source_int4_zero low))as[zl|]eqn:ZL;[|exact None].
 destruct(find_source_load_definition(source_loads state)(source_int4_zero high))as[zh|]eqn:ZH;[|exact None].
 destruct(int4_pair_layout_guard box state packet low high wl wh zl zh)eqn:Guard;[|exact None].
 exact(Some{|ipl_low:=low;ipl_high:=high;ipl_word_low:=wl;ipl_word_high:=wh;ipl_zero_low:=zl;ipl_zero_high:=zh;
 ipl_decode_low:=Low;ipl_decode_high:=High;ipl_find_word_low:=WL;ipl_find_word_high:=WH;
 ipl_find_zero_low:=ZL;ipl_find_zero_high:=ZH;ipl_guard:=Guard|}).
Defined.

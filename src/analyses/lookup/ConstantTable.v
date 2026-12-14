(** Exact raw-word semantics for a finite scalar selection chain and its
    bounded table access. Values are source data; no arithmetic is changed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
Import ListNotations.
Open Scope Z_scope.
Fixpoint select_constant_table (start:Z) (values:list Z) (fallback index:Z):Z:=
 match values with
 |[]=>fallback
 |value::rest=>if Z.eqb index start then value
   else select_constant_table (start+1) rest fallback index
 end.
Theorem select_constant_table_at:forall values start fallback index,
 select_constant_table start values fallback(start+Z.of_nat index)=nth index values fallback.
Proof.
 induction values as[|value rest IH];intros start fallback index;[destruct index;reflexivity|].
 destruct index as[|index].
 - cbn[select_constant_table nth];rewrite Z.add_0_r,Z.eqb_refl;reflexivity.
 - assert(Different:Z.eqb(start+Z.of_nat(S index))start=false)by(apply Z.eqb_neq;lia).
   cbn[select_constant_table nth];rewrite Different.
   replace(start+Z.of_nat(S index))with((start+1)+Z.of_nat index)by lia;apply IH.
Qed.
Definition constant_table_source (values:list Z) index:=
 select_constant_table 0 (firstn 15 values) (nth 15 values 0) index.
Definition constant_table_read (values:list Z) index:=
 nth (Nat.min(Z.to_nat index)15) values 0.
Theorem constant_table_source_read_exact:forall values index,
 length values=16%nat->0<=index->
 constant_table_source values index=constant_table_read values index.
Proof.
 intros values index Length Nonnegative.
 unfold constant_table_source,constant_table_read.
 replace index with(0+Z.of_nat(Z.to_nat index))at 1 by(rewrite Z2Nat.id;lia).
 rewrite select_constant_table_at.
 destruct(Nat.lt_ge_cases(Z.to_nat index)15)as[Inside|Outside].
 - rewrite Nat.min_l by lia.
   rewrite nth_firstn,(proj2(Nat.ltb_lt _ _)Inside).
   apply nth_indep;lia.
 - rewrite Nat.min_r by lia.
   rewrite nth_overflow;[reflexivity|rewrite length_firstn,Length;cbn;lia].
Qed.

(** A freeze may choose any raw word for poison. A defined source word is
    retained exactly. This prevents a table guard from introducing control
    dependence on an unselected poison operand. *)
Definition lookup_freezes (source:option Z) (native:Z):Prop:=
 forall value,source=Some value->native=value.
Fixpoint select_optional_table (pairs:list(option Z*option Z))
 (fallback index:option Z):option Z:=match pairs with
 |[]=>fallback
 |(key,value)::rest=>match index,key with
   |Some actual,Some expected=>if Z.eqb actual expected then value
      else select_optional_table rest fallback index
   |_,_=>None end
 end.
Fixpoint select_word_pairs (pairs:list(Z*Z)) (fallback index:Z):Z:=match pairs with
 |[]=>fallback
 |(key,value)::rest=>if Z.eqb index key then value
   else select_word_pairs rest fallback index end.
Definition lookup_pair_freezes (source:option Z*option Z)(native:Z*Z):Prop:=
 lookup_freezes(fst source)(fst native)/\lookup_freezes(snd source)(snd native).
Theorem frozen_table_keeps_every_defined_selection:forall source native fallback native_fallback index native_index value,
 Forall2 lookup_pair_freezes source native->
 lookup_freezes fallback native_fallback->lookup_freezes index native_index->
 select_optional_table source fallback index=Some value->
 select_word_pairs native native_fallback native_index=value.
Proof.
 intros source native fallback native_fallback index native_index value Pairs.
 induction Pairs as[|[key element][native_key native_element]rest native_rest Pair Pairs IH];
 intros Fallback Index Selected.
 - cbn[select_optional_table]in Selected;cbn[select_word_pairs];apply Fallback;exact Selected.
 - destruct Pair as[Key Element];cbn[fst snd]in Key,Element.
   destruct index as[actual|],key as[expected|];cbn[select_optional_table]in Selected;try discriminate.
   specialize(Index actual eq_refl);specialize(Key expected eq_refl);subst native_index native_key.
   cbn[select_word_pairs].
   destruct(Z.eqb actual expected)eqn:Same.
   + apply Element;exact Selected.
   + eapply IH;[exact Fallback| |exact Selected].
     intros candidate Equal;injection Equal as <-;reflexivity.
Qed.
Theorem canonical_word_pairs_are_offset_selection:forall values fallback index start,
 select_word_pairs(combine(map(fun n=>start+Z.of_nat n)(seq 0(length values)))values)fallback index=
 select_constant_table start values fallback index.
Proof.
 induction values as[|value rest IH];intros fallback index start;[reflexivity|].
 cbn[length seq map combine select_word_pairs select_constant_table].
 rewrite Z.add_0_r;destruct(Z.eqb index start);[reflexivity|].
 replace(map(fun n=>start+Z.of_nat n)(seq 1(length rest)))with
   (map(fun n=>(start+1)+Z.of_nat n)(seq 0(length rest))).
 - apply IH.
 - rewrite <-seq_shift,map_map;apply map_ext;intros n;cbn;lia.
Qed.

Definition canonical_lookup_pairs (words:list Z):list(Z*Z):=
 combine(map(fun n=>0+Z.of_nat n)(seq 0(length(firstn 15 words))))(firstn 15 words).
Theorem guarded_constant_lookup_keeps_every_defined_source_result:
 forall words source fallback index native_index value,
 length words=16%nat->0<=native_index->
 Forall2 lookup_pair_freezes source(canonical_lookup_pairs words)->
 lookup_freezes fallback(nth 15 words 0)->lookup_freezes index native_index->
 select_optional_table source fallback index=Some value->
 constant_table_read words native_index=value.
Proof.
 intros words source fallback index native_index value Length Nonnegative Pairs Fallback Index Selected.
 rewrite <-(constant_table_source_read_exact words native_index Length Nonnegative).
 unfold constant_table_source.
 rewrite <-canonical_word_pairs_are_offset_selection.
 eapply frozen_table_keeps_every_defined_selection;[exact Pairs|exact Fallback|exact Index|exact Selected].
Qed.

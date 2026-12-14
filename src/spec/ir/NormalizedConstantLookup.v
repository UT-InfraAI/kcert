(** A source selection chain and its exact raw-word table. The primitive
    expansion is retained verbatim, including every intermediate SSA result. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue NormalizedTypes NormalizedPrimitive.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Definition lookup_i32 := NormalizedInteger 32 Signless.
Definition lookup_i1 := NormalizedInteger 1 Signless.
Definition lookup_f32 := NormalizedFloating Binary32.
Record lookup_pair := { lookup_key:nat; lookup_value:nat; lookup_previous:nat;
 lookup_index:nat; lookup_result:nat; lookup_is_float:bool }.
Definition decode_lookup_pair (compare select:normalized_primitive) : option lookup_pair :=
 if String.eqb (primitive_name compare) "arith.cmpi" &&
 String.eqb (primitive_name select) "arith.select" &&
 Nat.eqb (primitive_region_count compare) 0 && Nat.eqb (primitive_region_count select) 0 then
 match primitive_operands compare,primitive_results compare,primitive_attributes compare,
 primitive_operands select,primitive_results select,primitive_attributes select with
 |[(index,NormalizedInteger 32 Signless);(key,NormalizedInteger 32 Signless)],[(cond,NormalizedInteger 1 Signless)],[(name,ComparisonPredicate Eq)],
 [(test,NormalizedInteger 1 Signless);(value,value_type);(previous,previous_type)],[(result,result_type)],[] =>
 let kind:=match value_type,previous_type,result_type with
 |NormalizedFloating Binary32,NormalizedFloating Binary32,NormalizedFloating Binary32=>Some true
 |NormalizedInteger 32 Signless,NormalizedInteger 32 Signless,NormalizedInteger 32 Signless=>Some false
 |_,_,_=>None end in
 match kind with Some is_float=>
 if Nat.eqb cond test && String.eqb name "predicate" then
 Some {|lookup_key:=key;lookup_value:=value;lookup_previous:=previous;lookup_index:=index;
   lookup_result:=result;lookup_is_float:=is_float|} else None
 |None=>None end
 |_,_,_,_,_,_=>None end else None.
Fixpoint decode_lookup_pairs fuel (body:list normalized_primitive) : option (list lookup_pair) :=
 match fuel,body with
 |O,[]=>Some []
 |S remaining,compare::select::rest=>match decode_lookup_pair compare select,decode_lookup_pairs remaining rest with
   |Some entry,Some following=>Some(entry::following)|_,_=>None end
 |_,_=>None end.
Fixpoint lookup_pairs_linkedb index previous is_float (pairs:list lookup_pair) := match pairs with
 |[]=>true
 |entry::rest=>Nat.eqb (lookup_index entry) index && Nat.eqb (lookup_previous entry) previous && Bool.eqb (lookup_is_float entry) is_float &&
 lookup_pairs_linkedb index (lookup_result entry) is_float rest end.
Lemma lookup_linked_pairs_keep_value_kind : forall pairs index previous is_float,
 lookup_pairs_linkedb index previous is_float pairs=true ->
 Forall (fun entry=>lookup_is_float entry=is_float) pairs.
Proof.
 induction pairs as [|entry rest IH];intros index previous is_float Checked;[constructor|].
 cbn [lookup_pairs_linkedb] in Checked.
 repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as [[[_ _] Kind] Tail].
 constructor.
 - destruct (lookup_is_float entry),is_float;cbn in Kind;congruence.
 - eapply IH;exact Tail.
Qed.
Record normalized_constant_lookup := { constant_lookup_body:list normalized_primitive;
 constant_lookup_words:list Z; constant_lookup_fresh_base:nat }.
Definition constant_lookup_expansion := constant_lookup_body.
Definition constant_lookup_pairs run := decode_lookup_pairs 15 (constant_lookup_body run).
Definition constant_lookup_shapeb run :=
 Nat.eqb (List.length (constant_lookup_words run)) 16 &&
 forallb (fun word=>(0<=?word)%Z && (word<?2^32)%Z) (constant_lookup_words run) &&
 match constant_lookup_pairs run with
 |Some (first::rest)=>lookup_pairs_linkedb (lookup_index first) (lookup_result first) (lookup_is_float first) rest
 | _=>false end.
Definition fresh_constant_lookup base run := {|constant_lookup_body:=constant_lookup_body run;
 constant_lookup_words:=constant_lookup_words run;constant_lookup_fresh_base:=base|}.
Definition constant_lookup_keys pairs := map lookup_key (rev pairs).
Definition constant_lookup_values pairs := match pairs with
 |first::_=>map lookup_value (rev pairs)++[lookup_previous first]|[]=>[] end.

Fixpoint lookup_words_eqb (left right:list Z):bool:=match left,right with
 |[],[]=>true|a::xs,b::ys=>Z.eqb a b && lookup_words_eqb xs ys|_,_=>false end.
Lemma lookup_words_eqb_spec:forall left right,
 lookup_words_eqb left right=true<->left=right.
Proof.
 induction left as[|a rest IH];intros[|b tail];cbn;try(split;intros;congruence).
 rewrite Bool.andb_true_iff,Z.eqb_eq,IH;split;[intros[-> ->];reflexivity|intros Equal;injection Equal as -> ->;auto].
Qed.
Theorem fresh_constant_lookup_keeps_expansion:forall base run,
 constant_lookup_expansion(fresh_constant_lookup base run)=constant_lookup_expansion run.
Proof. reflexivity. Qed.
Theorem fresh_constant_lookup_keeps_shape:forall base run,
 constant_lookup_shapeb(fresh_constant_lookup base run)=constant_lookup_shapeb run.
Proof. reflexivity. Qed.

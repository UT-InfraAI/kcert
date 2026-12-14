(** A paired INT4 lowering retains the two original signed FP16 conversions.
    Context validation must establish their source decode provenance and layout
    before native emission can use the packed instruction sequence. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat NArith.NArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding StaticTypes NormalizedTypes NormalizedPrimitive.
Import ListNotations.
Open Scope string_scope.
Record normalized_int4_pair:={
 int4_pair_low_source:nat;int4_pair_high_source:nat;
 int4_pair_low_result:nat;int4_pair_high_result:nat;
 int4_pair_word:nat;int4_pair_zero:nat;int4_pair_shift:nat;
 int4_pair_fresh_base:nat
}.
Definition int4_pair_cast source result:normalized_primitive:={|
 primitive_name:="arith.sitofp";primitive_operands:=[(source,NormalizedInteger 32 Signless)];
 primitive_results:=[(result,NormalizedFloating Binary16)];primitive_attributes:=[];primitive_region_count:=0;primitive_static_site:=0%N|}.
Definition int4_pair_expansion pair:=[int4_pair_cast(int4_pair_low_source pair)(int4_pair_low_result pair);
 int4_pair_cast(int4_pair_high_source pair)(int4_pair_high_result pair)].
Definition int4_pair_shapeb pair:=
 negb(Nat.eqb(int4_pair_low_result pair)(int4_pair_high_source pair))&&
 negb(Nat.eqb(int4_pair_low_result pair)(int4_pair_high_result pair)).
Definition int4_pair_native_inputs pair:=[int4_pair_word pair;int4_pair_zero pair;int4_pair_shift pair].
Definition int4_pair_inputs_typedb(env:type_environment)pair:=forallb(fun id=>match env id with
 |Some(ScalarType(Integer W32))=>true|_=>false end)(int4_pair_native_inputs pair).
Theorem int4_pair_native_inputs_typed:forall env pair,
 int4_pair_inputs_typedb env pair=true->forall id,In id(int4_pair_native_inputs pair)->env id=Some(ScalarType(Integer W32)).
Proof.
 intros env pair Checked id Member;unfold int4_pair_inputs_typedb in Checked;apply forallb_forall with(x:=id)in Checked;[|exact Member].
 destruct(env id)as[ty|];[|discriminate];destruct ty as[scalar|view|format|format view];try discriminate.
 destruct scalar as[width|];try discriminate;destruct width;try discriminate;reflexivity.
Qed.
Definition fresh_int4_pair base pair:normalized_int4_pair:={|
 int4_pair_low_source:=int4_pair_low_source pair;int4_pair_high_source:=int4_pair_high_source pair;
 int4_pair_low_result:=int4_pair_low_result pair;int4_pair_high_result:=int4_pair_high_result pair;
 int4_pair_word:=int4_pair_word pair;int4_pair_zero:=int4_pair_zero pair;int4_pair_shift:=int4_pair_shift pair;
 int4_pair_fresh_base:=base|}.
Theorem fresh_int4_pair_expansion:forall base pair,int4_pair_expansion(fresh_int4_pair base pair)=int4_pair_expansion pair.
Proof. reflexivity. Qed.
Theorem fresh_int4_pair_shape:forall base pair,int4_pair_shapeb(fresh_int4_pair base pair)=int4_pair_shapeb pair.
Proof. reflexivity. Qed.
